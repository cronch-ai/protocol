use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::message::{Call, Envelope, Extension, Outcome, Payload};
use crate::object::{decode_value, Construction, Object};
use crate::signed::{self, Key, Signatures};
use crate::wire::{self, Fields};
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit, Nonce, Tag};

mod bounty;
#[cfg(feature = "crypto")]
pub use bounty::{accept_entries, accept_entry, payout, read, sign_head, verify_head};
pub use bounty::{Commit, Entries, Entry, Head, Read, Reveal, Terms};
#[cfg(feature = "crypto")]
pub use bounty::{Item, Log, LogError, Payment, Payout};

pub const NAMESPACE: &str = "exchange/v1";
pub const SEALED: &str = "exchange/v1:sealed";
pub const DISPUTE: &str = "exchange/v1:dispute";
pub const RULING: &str = "exchange/v1:ruling";
pub const ENTRY: &str = "exchange/v1:entry";
pub const COMMIT: &str = "exchange/v1:commit";
pub const REVEAL: &str = "exchange/v1:reveal";
pub const HEAD: &str = "exchange/v1:head";
pub const READ: &str = "exchange/v1:read";
pub const ENTRIES: &str = "exchange/v1:entries";

pub const EVIDENCE: &str = "exchange/v1:evidence";

pub const RULING_PREFIX: &[u8; 26] = b"cronch/exchange/v1/ruling\0";
pub const HEAD_PREFIX: &[u8; 24] = b"cronch/exchange/v1/head\0";

pub const KEY_LEN: usize = 32;
pub const TAG_LEN: usize = 16;

/// The checkers whose results a bounty accepts for one language, each named by the content hash
/// of its program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rule {
    Any(BTreeSet<Hash>),
    All(BTreeSet<Hash>),
}

impl Rule {
    fn checkers(&self) -> &BTreeSet<Hash> {
        match self {
            Rule::Any(checkers) | Rule::All(checkers) => checkers,
        }
    }

    /// Whether the rule is met when exactly the checkers in `passed` pass an answer.
    pub fn met(&self, passed: &BTreeSet<Hash>) -> bool {
        match self {
            Rule::Any(checkers) => !checkers.is_disjoint(passed),
            Rule::All(checkers) => checkers.is_subset(passed),
        }
    }

    fn as_value(&self) -> Value {
        let name = match self {
            Rule::Any(_) => "any",
            Rule::All(_) => "all",
        };
        let links = self.checkers().iter().map(Hash::to_link).collect();
        wire::map(vec![(name, Value::Array(links))])
    }

    fn from_value(value: Value) -> Result<Rule, Error> {
        let Value::Map(entries) = value else {
            return Err(Error::Invalid("a rule that isn't a map"));
        };
        let mut f = Fields::untyped(entries);
        let (any, all) = (f.optional("any"), f.optional("all"));
        f.finish()?;
        let (links, any) = match (any, all) {
            (Some(links), None) => (links, true),
            (None, Some(links)) => (links, false),
            _ => return Err(Error::Invalid("a rule that isn't any or all")),
        };
        let Value::Array(links) = links else {
            return Err(Error::Invalid("a rule's checkers aren't a list"));
        };
        let mut checkers = BTreeSet::new();
        for link in &links {
            let checker = wire::to_link(link)?;
            if checkers.last().is_some_and(|last| *last >= checker) {
                return Err(Error::Invalid(
                    "a rule's checkers aren't in ascending order",
                ));
            }
            checkers.insert(checker);
        }
        Ok(if any {
            Rule::Any(checkers)
        } else {
            Rule::All(checkers)
        })
    }
}

/// What a bounty adds to its price: who holds it, the log it is posted on, the requester's
/// checkers by the content hash of each language, and how long it lasts, in the quantum of that
/// log's clock.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Posting {
    pub holder: String,
    pub log: Hash,
    pub checkers: BTreeMap<Hash, Rule>,
    pub expiry: Option<u64>,
}

impl Posting {
    /// The rule for goals in `language`, if the offer has one.
    pub fn rule(&self, language: &Hash) -> Option<&Rule> {
        self.checkers.get(language)
    }

    /// Whether the answer `construction` to `goal` is accepted by the check receipts among
    /// `objects` that a key in `holder` signed: the keys of the offer's holder. A check run is read
    /// as the check receipt it stands for.
    #[cfg(feature = "crypto")]
    pub fn accepts(
        &self,
        goal: &crate::object::Goal,
        construction: &Hash,
        objects: &[crate::object::Object],
        holder: &[Key],
    ) -> bool {
        use crate::object::{CheckResult, Object};
        let Some(rule) = self.rule(&goal.language) else {
            return false;
        };
        let goal = goal.content_hash();
        let (mut passed, mut failed) = (BTreeSet::new(), BTreeSet::new());
        for object in objects {
            let (about, checker, result, signer) = match object {
                Object::CheckReceipt(r) => (
                    (r.construction, r.goal),
                    r.checker,
                    r.result,
                    signed::verify_check_receipt(r),
                ),
                Object::CheckRun(r) => (
                    (r.construction, r.goal),
                    r.checker,
                    r.verdict,
                    signed::verify_check_run(r),
                ),
                _ => continue,
            };
            let trusted =
                about == (*construction, goal) && signer.is_ok_and(|key| holder.contains(&key));
            if trusted {
                match result {
                    CheckResult::Passed => passed.insert(checker),
                    CheckResult::Failed => failed.insert(checker),
                };
            }
        }
        rule.met(&passed.difference(&failed).copied().collect())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Mode {
    Sale { arbiter: Option<Box<Key>> },
    Bounty(Posting),
}

/// The `exchange/v1` data of a `solve`: a price, for one sealed construction from one solver (a
/// sale), or for the answers that first close the goal on a log (a bounty).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Offer {
    price: BTreeMap<String, u64>,
    mode: Mode,
}

/// Whether `s` names a party: a decentralized identifier.
pub fn is_party(s: &str) -> bool {
    let mut parts = s.splitn(3, ':');
    let (scheme, method, id) = (parts.next(), parts.next(), parts.next());
    let lower = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit();
    let id_char = |c: char| c.is_ascii_alphanumeric() || "._%:-".contains(c);
    scheme == Some("did")
        && method.is_some_and(|m| !m.is_empty() && m.chars().all(lower))
        && id.is_some_and(|i| !i.is_empty() && i.chars().all(id_char))
}

impl Offer {
    /// An offer of a sale.
    pub fn new(price: BTreeMap<String, u64>, arbiter: Option<Key>) -> Option<Offer> {
        let units_ok = price.keys().all(|u| wire::is_extension_name(u.as_bytes()));
        (!price.is_empty() && units_ok).then_some(Offer {
            price,
            mode: Mode::Sale {
                arbiter: arbiter.map(Box::new),
            },
        })
    }

    /// An offer of a bounty of `amount` of `unit`.
    pub fn bounty(unit: &str, amount: u64, posting: Posting) -> Option<Offer> {
        let ok = wire::is_extension_name(unit.as_bytes())
            && is_party(&posting.holder)
            && !posting.checkers.is_empty()
            && posting.checkers.values().all(|r| !r.checkers().is_empty())
            && posting.expiry != Some(0);
        ok.then(|| Offer {
            price: BTreeMap::from([(unit.into(), amount)]),
            mode: Mode::Bounty(posting),
        })
    }

    pub fn price(&self) -> &BTreeMap<String, u64> {
        &self.price
    }
    pub fn arbiter(&self) -> Option<&Key> {
        match &self.mode {
            Mode::Sale { arbiter } => arbiter.as_deref(),
            Mode::Bounty(_) => None,
        }
    }
    /// The bounty's posting, or `None` for a sale.
    pub fn posting(&self) -> Option<&Posting> {
        match &self.mode {
            Mode::Sale { .. } => None,
            Mode::Bounty(posting) => Some(posting),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let price = wire::owned_map(
            self.price
                .iter()
                .map(|(unit, amount)| (unit.as_bytes().to_vec(), Value::Uint(*amount)))
                .collect(),
        );
        let mut entries = vec![("price", price)];
        match &self.mode {
            Mode::Sale { arbiter } => {
                entries.extend(arbiter.as_ref().map(|a| ("arbiter", a.as_value())))
            }
            Mode::Bounty(posting) => {
                entries.push(("holder", wire::text(&posting.holder)));
                entries.push(("log", wire::hash(&posting.log)));
                let checkers = posting
                    .checkers
                    .iter()
                    .map(|(language, rule)| (language.to_string().into_bytes(), rule.as_value()))
                    .collect();
                entries.push(("checkers", wire::owned_map(checkers)));
                entries.extend(posting.expiry.map(|e| ("expiry", Value::Uint(e))));
            }
        }
        cbor::encode(&wire::map(entries))
    }

    pub fn decode(bytes: &[u8]) -> Result<Offer, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("exchange/v1 data isn't a map")),
        };
        let Value::Map(entries) = f.required("price")? else {
            return Err(Error::Invalid("a price that isn't a map"));
        };
        let mut price = BTreeMap::new();
        for (unit, amount) in entries {
            let unit = wire::to_text(Value::Text(unit))?;
            let Value::Uint(amount) = amount else {
                return Err(Error::Invalid("an amount that isn't an integer"));
            };
            price.insert(unit, amount);
        }
        let offer = match f.optional("log") {
            None => {
                let arbiter = f.optional("arbiter").map(Key::from_value).transpose()?;
                Offer::new(price, arbiter)
            }
            Some(log) => {
                let posting = Posting {
                    holder: wire::to_text(f.required("holder")?)?,
                    log: wire::to_hash(&log)?,
                    checkers: to_checkers(f.required("checkers")?)?,
                    expiry: f.optional("expiry").map(to_uint).transpose()?,
                };
                match (price.pop_first(), price.is_empty()) {
                    (Some((unit, amount)), true) => Offer::bounty(&unit, amount, posting),
                    _ => None,
                }
            }
        };
        f.finish()?;
        offer.ok_or(Error::Invalid(
            "a price or a posting that isn't well formed",
        ))
    }

    pub fn of(envelope: &Envelope) -> Result<Option<Offer>, Error> {
        envelope
            .data(NAMESPACE)
            .map(|d| Offer::decode(d))
            .transpose()
    }
}

fn to_checkers(value: Value) -> Result<BTreeMap<Hash, Rule>, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("checkers that aren't a map"));
    };
    let mut checkers = BTreeMap::new();
    for (language, rule) in entries {
        let language = wire::to_text(Value::Text(language))?
            .parse()
            .map_err(|_| Error::Invalid("a language that isn't a hash's text form"))?;
        checkers.insert(language, Rule::from_value(rule)?);
    }
    Ok(checkers)
}

pub(crate) fn to_uint(value: Value) -> Result<u64, Error> {
    match value {
        Value::Uint(n) => Ok(n),
        _ => Err(Error::Invalid("not an integer")),
    }
}

/// A proof, in a system the requester may or may not trust, that a sealed construction satisfies the offer's goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidityProof {
    pub system: String,
    pub proof: Vec<u8>,
}

/// A solver's answer to an offer: the content hash of a construction, and the construction's
/// encoding encrypted under a key whose digest is the lock.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sealed {
    construction: Hash,
    ciphertext: Vec<u8>,
    lock: Hash,
    pay_to: Option<String>,
    proof: Option<ValidityProof>,
}

impl Sealed {
    pub fn new(
        construction: Hash,
        ciphertext: Vec<u8>,
        lock: Hash,
        pay_to: Option<String>,
        proof: Option<ValidityProof>,
    ) -> Option<Sealed> {
        let proof_ok = proof
            .as_ref()
            .is_none_or(|p| !p.system.is_empty() && !p.proof.is_empty());
        let ok = ciphertext.len() >= TAG_LEN && pay_to.as_ref().is_none_or(|u| !u.is_empty());
        (ok && proof_ok).then_some(Sealed {
            construction,
            ciphertext,
            lock,
            pay_to,
            proof,
        })
    }

    /// The content hash of the construction being sold.
    pub fn content_hash(&self) -> &Hash {
        &self.construction
    }
    pub fn ciphertext(&self) -> &[u8] {
        &self.ciphertext
    }
    pub fn lock(&self) -> &Hash {
        &self.lock
    }
    pub fn pay_to(&self) -> Option<&str> {
        self.pay_to.as_deref()
    }
    pub fn proof(&self) -> Option<&ValidityProof> {
        self.proof.as_ref()
    }

    pub fn to_outcome(&self) -> Outcome {
        let mut fields = vec![
            ("construction", wire::hash(&self.construction)),
            ("ciphertext", wire::bytes(&self.ciphertext)),
            ("lock", wire::hash(&self.lock)),
        ];
        if let Some(u) = &self.pay_to {
            fields.push(("pay_to", wire::text(u)));
        }
        if let Some(p) = &self.proof {
            let proof = wire::map(vec![
                ("system", wire::text(&p.system)),
                ("proof", wire::bytes(&p.proof)),
            ]);
            fields.push(("proof", proof));
        }
        Outcome::Extension(Extension::known(SEALED, fields))
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Sealed>, Error> {
        let Some(mut f) = fields_of(outcome, SEALED)? else {
            return Ok(None);
        };
        let construction = wire::to_hash(&f.required("construction")?)?;
        let ciphertext = wire::to_bytes(f.required("ciphertext")?)?;
        let lock = wire::to_hash(&f.required("lock")?)?;
        let pay_to = f.optional("pay_to").map(wire::to_text).transpose()?;
        let proof = f.optional("proof").map(to_proof).transpose()?;
        f.finish()?;
        Sealed::new(construction, ciphertext, lock, pay_to, proof)
            .map(Some)
            .ok_or(Error::Invalid(
                "a ciphertext shorter than its tag, or an empty pay_to or proof",
            ))
    }
}

fn to_proof(value: Value) -> Result<ValidityProof, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("a proof that isn't a map"));
    };
    let mut f = Fields::untyped(entries);
    let system = wire::to_text(f.required("system")?)?;
    let proof = wire::to_bytes(f.required("proof")?)?;
    f.finish()?;
    Ok(ValidityProof { system, proof })
}

/// Why opening a sealed construction fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenError {
    /// The key's digest is not the lock.
    Lock,
    /// The tag does not verify.
    Tag,
    /// The plaintext's digest is not the sealed content hash, or the plaintext is not the
    /// encoding of a construction without links.
    Construction,
}

fn nonce() -> Nonce {
    Nonce::from([0; 12])
}

/// Seals `construction` under `key`, which must be fresh and random. `None` if the construction
/// is not well formed or contains a link: this version sells only constructions without links.
pub fn seal(key: &[u8; KEY_LEN], construction: &Construction) -> Option<Sealed> {
    if !construction.links().is_empty() {
        return None;
    }
    let plaintext = Object::Construction(construction.clone()).encode();
    Construction::decode(&plaintext).ok()?;
    let mut sealed = Sealed {
        construction: Hash::of(&plaintext),
        ciphertext: plaintext,
        lock: Hash::of(key),
        pay_to: None,
        proof: None,
    };
    let aad = sealed.construction.to_multihash();
    let cipher = ChaCha20Poly1305::new(&(*key).into());
    let tag = cipher
        .encrypt_inout_detached(&nonce(), &aad, sealed.ciphertext.as_mut_slice().into())
        .ok()?;
    sealed.ciphertext.extend_from_slice(&tag);
    Some(sealed)
}

/// Opens `sealed` with `key`, as the construction its content hash commits to.
pub fn open(sealed: &Sealed, key: &[u8]) -> Result<Construction, OpenError> {
    let key: [u8; KEY_LEN] = key.try_into().map_err(|_| OpenError::Lock)?;
    if Hash::of(&key) != sealed.lock {
        return Err(OpenError::Lock);
    }
    let split = sealed
        .ciphertext
        .len()
        .checked_sub(TAG_LEN)
        .ok_or(OpenError::Tag)?;
    let (encrypted, tag) = sealed.ciphertext.split_at(split);
    let tag = Tag::try_from(tag).map_err(|_| OpenError::Tag)?;
    let mut plaintext = encrypted.to_vec();
    let aad = sealed.construction.to_multihash();
    ChaCha20Poly1305::new(&key.into())
        .decrypt_inout_detached(&nonce(), &aad, plaintext.as_mut_slice().into(), &tag)
        .map_err(|_| OpenError::Tag)?;
    if Hash::of(&plaintext) != sealed.construction {
        return Err(OpenError::Construction);
    }
    let construction = Construction::decode(&plaintext).map_err(|_| OpenError::Construction)?;
    if !construction.links().is_empty() {
        return Err(OpenError::Construction);
    }
    Ok(construction)
}

/// A requester's call to an arbiter, with the evidence of an exchange whose construction failed its check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dispute {
    pub offer: Vec<u8>,
    pub response: Vec<u8>,
    pub key: [u8; KEY_LEN],
}

impl Dispute {
    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            DISPUTE,
            vec![
                ("offer", wire::bytes(&self.offer)),
                ("response", wire::bytes(&self.response)),
                ("key", wire::bytes(&self.key)),
            ],
        ))
    }

    pub fn of(call: &Call) -> Result<Option<Dispute>, Error> {
        let Call::Extension(e) = call else {
            return Ok(None);
        };
        if e.namespace() != NAMESPACE {
            return Ok(None);
        }
        if [COMMIT, REVEAL, HEAD, READ].contains(&e.kind()) {
            return Ok(None);
        }
        if e.kind() != DISPUTE {
            return Err(Error::Invalid("an exchange/v1 call that isn't defined"));
        }
        let mut f = e.reader();
        let offer = wire::to_bytes(f.required("offer")?)?;
        let response = wire::to_bytes(f.required("response")?)?;
        let key = wire::to_bytes(f.required("key")?)?
            .try_into()
            .map_err(|_| Error::Invalid("a key not 32 bytes long"))?;
        f.finish()?;
        Ok(Some(Dispute {
            offer,
            response,
            key,
        }))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Valid,
    Invalid,
}

impl Verdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Valid => "valid",
            Verdict::Invalid => "invalid",
        }
    }
}

/// An arbiter's signed statement of whether a sealed construction satisfies the offer's goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ruling {
    pub request: Hash,
    pub construction: Hash,
    pub verdict: Verdict,
    pub arbiter: Key,
    pub signature: Signatures,
}

impl Ruling {
    fn unsigned_fields(&self) -> Vec<(&'static str, Value)> {
        vec![
            ("request", wire::hash(&self.request)),
            ("construction", wire::hash(&self.construction)),
            ("verdict", wire::text(self.verdict.as_str())),
            ("arbiter", self.arbiter.as_value()),
        ]
    }

    pub fn signed_bytes(&self) -> Vec<u8> {
        let mut fields = self.unsigned_fields();
        fields.push(("type", wire::text(RULING)));
        let mut out = RULING_PREFIX.to_vec();
        out.extend_from_slice(&cbor::encode(&wire::map(fields)));
        out
    }

    pub fn to_outcome(&self) -> Outcome {
        let mut fields = self.unsigned_fields();
        fields.push(("signature", self.signature.as_value()));
        Outcome::Extension(Extension::known(RULING, fields))
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Ruling>, Error> {
        let Some(mut f) = fields_of(outcome, RULING)? else {
            return Ok(None);
        };
        let request = wire::to_hash(&f.required("request")?)?;
        let construction = wire::to_hash(&f.required("construction")?)?;
        let verdict = match wire::to_text(f.required("verdict")?)?.as_str() {
            "valid" => Verdict::Valid,
            "invalid" => Verdict::Invalid,
            _ => return Err(Error::Invalid("a verdict neither valid nor invalid")),
        };
        let arbiter = Key::from_value(f.required("arbiter")?)?;
        let signature = Signatures::from_value(f.required("signature")?)?;
        f.finish()?;
        if !arbiter.same_algorithms(&signature) {
            return Err(Error::Invalid(
                "signatures for other algorithms than the key's",
            ));
        }
        Ok(Some(Ruling {
            request,
            construction,
            verdict,
            arbiter,
            signature,
        }))
    }
}

/// The fields of an `exchange/v1` result of kind `kind`, or `None` for any other result.
pub(crate) fn fields_of(outcome: &Outcome, kind: &str) -> Result<Option<Fields>, Error> {
    let Outcome::Extension(e) = outcome else {
        return Ok(None);
    };
    if e.namespace() != NAMESPACE {
        return Ok(None);
    }
    if ![SEALED, RULING, ENTRY, ENTRIES].contains(&e.kind()) {
        return Err(Error::Invalid("an exchange/v1 result that isn't defined"));
    }
    Ok((e.kind() == kind).then(|| e.reader()))
}

/// Checks the rules of `exchange/v1` that a message alone can show.
pub fn check(envelope: &Envelope) -> Result<(), Error> {
    let signed_required = signed::is_required(envelope);
    if Offer::of(envelope)?.is_some() {
        if !matches!(envelope.payload, Payload::Call(Call::Solve(_))) {
            return Err(Error::Invalid(
                "exchange/v1 data on a message that isn't a solve",
            ));
        }
        if !envelope.is_required(NAMESPACE) || !signed_required {
            return Err(Error::Invalid(
                "an offer that doesn't require exchange/v1 and signed/v1",
            ));
        }
    }
    match &envelope.payload {
        Payload::Call(call) => {
            if Dispute::of(call)?.is_some() && !signed_required {
                return Err(Error::Invalid("a dispute without signed/v1 required"));
            }
            Commit::of(call)?;
            Reveal::of(call)?;
            Head::of(call)?;
            Read::of(call)?;
        }
        Payload::Response(r) => {
            if Sealed::of(&r.result)?.is_some() && !signed_required {
                return Err(Error::Invalid(
                    "a sealed construction without signed/v1 required",
                ));
            }
            Ruling::of(&r.result)?;
            if Entry::of(&r.result)?.is_some() && !signed_required {
                return Err(Error::Invalid("an entry without signed/v1 required"));
            }
            if Entries::of(&r.result)?.is_some() && !signed_required {
                return Err(Error::Invalid("entries without signed/v1 required"));
            }
        }
        Payload::Object(_) => {}
    }
    Ok(())
}

#[cfg(feature = "crypto")]
pub use crypto::{accept_ruling, accept_sealed, arbitrate, sign_ruling, verify_ruling};
#[cfg(feature = "crypto")]
pub use crypto::{Discard, Evidence};

#[cfg(feature = "crypto")]
pub(crate) mod crypto {
    use super::{check, open, Dispute, Offer, OpenError, Ruling, Sealed, Verdict};
    use crate::error::Error;
    use crate::hash::Hash;
    use crate::message::{self, Call, Envelope, Mismatch, Outcome, Payload, Response, Solve};
    use crate::object::{Construction, Goal};
    use crate::signed::{self, Key, SecretKey, Signatures, Signed};
    use alloc::vec::Vec;

    pub fn sign_ruling(
        secret_key: &SecretKey,
        request: Hash,
        construction: Hash,
        verdict: Verdict,
    ) -> Option<Ruling> {
        let arbiter = signed::public_key(secret_key);
        let mut ruling = Ruling {
            request,
            construction,
            verdict,
            arbiter,
            signature: Signatures::placeholder(&arbiter),
        };
        ruling.signature = signed::sign_bytes(secret_key, &ruling.signed_bytes())?;
        Some(ruling)
    }

    pub fn verify_ruling(ruling: &Ruling) -> bool {
        signed::verify_bytes(&ruling.arbiter, &ruling.signed_bytes(), &ruling.signature)
    }

    impl Offer {
        /// A signed `solve` for `goal` carrying this offer, for the solver `audience` if given.
        pub fn envelope(
            &self,
            goal: Goal,
            nonce: Vec<u8>,
            requester_key: &SecretKey,
            audience: Option<Key>,
        ) -> Option<Envelope> {
            let mut envelope = Envelope::new(nonce, Payload::Call(Call::Solve(Solve::new(goal))));
            envelope.insert_extension(super::NAMESPACE.into(), self.encode(), true);
            signed::sign(&mut envelope, requester_key, audience, true)?;
            Some(envelope)
        }
    }

    impl Sealed {
        /// A response to `offer` carrying this sealed construction, signed by the solver.
        pub fn envelope(
            &self,
            offer: &Envelope,
            nonce: Vec<u8>,
            solver_key: &SecretKey,
        ) -> Option<Envelope> {
            let audience = Signed::of(offer).ok().flatten().map(|s| *s.key());
            let response = Response::new(offer.request_hash(), self.to_outcome());
            let mut envelope = Envelope::new(nonce, Payload::Response(response));
            signed::sign(&mut envelope, solver_key, audience, true)?;
            Some(envelope)
        }
    }

    impl Dispute {
        pub fn envelope(
            &self,
            nonce: Vec<u8>,
            requester_key: &SecretKey,
            arbiter: Key,
        ) -> Option<Envelope> {
            let mut envelope = Envelope::new(nonce, Payload::Call(self.to_call()));
            signed::sign(&mut envelope, requester_key, Some(arbiter), true)?;
            Some(envelope)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Discard {
        Mismatch(Mismatch),
        Invalid(Error),
        /// A ruling about another exchange, or by another arbiter.
        OtherExchange,
        BadSignature,
    }

    /// The signer of `envelope`, by the conditions of signed/v1 other than its audience.
    pub(crate) fn signer(envelope: &Envelope) -> Option<Key> {
        let audience = Signed::of(envelope).ok().flatten()?.audience().copied();
        signed::verify(envelope, audience.as_slice()).ok().flatten()
    }

    /// The sealed construction that `response` answers `offer` with, if a requester would not
    /// discard it.
    pub fn accept_sealed(offer: &Envelope, response: &Envelope) -> Result<Option<Sealed>, Discard> {
        let Payload::Response(r) = &response.payload else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        let outcome = message::accept(offer, r).map_err(Discard::Mismatch)?;
        if Ruling::of(outcome).map_err(Discard::Invalid)?.is_some() {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        }
        let Some(sealed) = Sealed::of(outcome).map_err(Discard::Invalid)? else {
            return Ok(None);
        };
        let Payload::Call(Call::Solve(_)) = &offer.payload else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        let sale = Offer::of(offer)
            .map_err(Discard::Invalid)?
            .is_some_and(|o| o.posting().is_none());
        if !sale {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        }
        if signer(response).is_none() {
            return Err(Discard::BadSignature);
        }
        Ok(Some(sealed))
    }

    /// The ruling that `response` answers `dispute` with, if a requester would not discard it.
    pub fn accept_ruling(
        dispute: &Envelope,
        response: &Response,
    ) -> Result<Option<Ruling>, Discard> {
        let outcome = message::accept(dispute, response).map_err(Discard::Mismatch)?;
        if let Outcome::Failure(_) = outcome {
            return Ok(None);
        }
        let ruling = Ruling::of(outcome)
            .map_err(Discard::Invalid)?
            .ok_or(Discard::Mismatch(Mismatch::WrongKind))?;
        let Payload::Call(call) = &dispute.payload else {
            return Err(Discard::Mismatch(Mismatch::NotACall));
        };
        let d = Dispute::of(call)
            .map_err(Discard::Invalid)?
            .ok_or(Discard::Mismatch(Mismatch::WrongKind))?;
        let offer = Envelope::decode(&d.offer).map_err(Discard::Invalid)?;
        let sealed = Envelope::decode(&d.response)
            .ok()
            .and_then(|e| match e.payload {
                Payload::Response(r) => Sealed::of(&r.result).ok().flatten(),
                _ => None,
            })
            .ok_or(Discard::OtherExchange)?;
        let arbiter = Offer::of(&offer)
            .ok()
            .flatten()
            .and_then(|o| o.arbiter().copied());
        if ruling.request != offer.request_hash()
            || ruling.construction != *sealed.content_hash()
            || arbiter != Some(ruling.arbiter)
        {
            return Err(Discard::OtherExchange);
        }
        if !super::verify_ruling(&ruling) {
            return Err(Discard::BadSignature);
        }
        Ok(Some(ruling))
    }

    /// An exchange that a dispute's evidence establishes: the offer's request hash, the sealed
    /// content hash, and the result of opening the sealed construction with the dispute's key.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Evidence {
        pub request: Hash,
        pub construction: Hash,
        pub opened: Result<Construction, OpenError>,
    }

    /// The exchange that `dispute`, sent to the arbiter whose key is `arbiter`, establishes, or
    /// `None` if the arbiter responds with `exchange/v1:evidence`. The arbiter then checks any
    /// opened construction, and rules.
    pub fn arbitrate(dispute: &Envelope, arbiter: &Key) -> Option<Evidence> {
        let Payload::Call(call) = &dispute.payload else {
            return None;
        };
        let d = Dispute::of(call).ok().flatten()?;
        let offer = Envelope::decode(&d.offer).ok()?;
        let response = Envelope::decode(&d.response).ok()?;
        check(&offer).ok()?;
        check(&response).ok()?;
        let terms = Offer::of(&offer).ok().flatten()?;
        let requester = signer(&offer)?;
        if terms.arbiter() != Some(arbiter) || signer(dispute) != Some(requester) {
            return None;
        }
        let sealed = accept_sealed(&offer, &response).ok().flatten()?;
        if Hash::of(&d.key) != *sealed.lock() {
            return None;
        }
        Some(Evidence {
            request: offer.request_hash(),
            construction: *sealed.content_hash(),
            opened: open(&sealed, &d.key),
        })
    }
}
