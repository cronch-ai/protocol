use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::header::Header;
use crate::message::{Call, Envelope, Extension, Outcome, Payload};
use crate::object::{decode_value, Construction};
use crate::signed::{self, PublicKey, SIGNATURE_LEN};
use crate::wire::{self, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit, Nonce, Tag};

pub const NAMESPACE: &str = "exchange/v1";
pub const SEALED: &str = "exchange/v1:sealed";
pub const DISPUTE: &str = "exchange/v1:dispute";
pub const RULING: &str = "exchange/v1:ruling";

pub const EVIDENCE: &str = "exchange/v1:evidence";

pub const RULING_PREFIX: &[u8; 26] = b"cronch/exchange/v1/ruling\0";

pub const KEY_LEN: usize = 32;
pub const TAG_LEN: usize = 16;

/// The `exchange/v1` data of a `solve`: what the requester offers to pay, and to whom disputes go.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Offer {
    price: BTreeMap<String, u64>,
    arbiter: Option<PublicKey>,
}

impl Offer {
    pub fn new(price: BTreeMap<String, u64>, arbiter: Option<PublicKey>) -> Option<Offer> {
        let units_ok = price.keys().all(|u| wire::is_extension_name(u.as_bytes()));
        (!price.is_empty() && units_ok).then_some(Offer { price, arbiter })
    }

    pub fn price(&self) -> &BTreeMap<String, u64> {
        &self.price
    }
    pub fn arbiter(&self) -> Option<&PublicKey> {
        self.arbiter.as_ref()
    }

    pub fn encode(&self) -> Vec<u8> {
        let price = wire::owned_map(
            self.price
                .iter()
                .map(|(unit, amount)| (unit.as_bytes().to_vec(), Value::Uint(*amount)))
                .collect(),
        );
        let mut entries = vec![("price", price)];
        if let Some(arbiter) = &self.arbiter {
            entries.push(("arbiter", wire::bytes(&arbiter.0)));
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
        let arbiter = f.optional("arbiter").map(public_key_of).transpose()?;
        f.finish()?;
        Offer::new(price, arbiter)
            .ok_or(Error::Invalid("an empty price, or one that isn't in units"))
    }

    pub fn of(envelope: &Envelope) -> Result<Option<Offer>, Error> {
        envelope
            .data(NAMESPACE)
            .map(|d| Offer::decode(d))
            .transpose()
    }
}

/// A proof, in a system the requester may or may not trust, that a sealed term satisfies its goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidityProof {
    pub system: String,
    pub proof: Vec<u8>,
}

/// A solver's answer to an offer: a construction's header, and its term encrypted under a key
/// whose digest is the lock.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sealed {
    goal: Hash,
    term: Hash,
    ciphertext: Vec<u8>,
    lock: Hash,
    pay_to: Option<String>,
    proof: Option<ValidityProof>,
}

impl Sealed {
    pub fn new(
        goal: Hash,
        term: Hash,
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
            goal,
            term,
            ciphertext,
            lock,
            pay_to,
            proof,
        })
    }

    pub fn goal(&self) -> &Hash {
        &self.goal
    }
    pub fn term(&self) -> &Hash {
        &self.term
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

    pub fn header(&self) -> Header {
        Header::Construction {
            goal: self.goal,
            term: self.term,
            holes: BTreeSet::new(),
            deps: BTreeSet::new(),
        }
    }

    /// The content hash of the construction being sold.
    pub fn content_hash(&self) -> Hash {
        self.header().content_hash()
    }

    pub fn to_outcome(&self) -> Outcome {
        let header = cbor::decode(&self.header().encode()).unwrap_or(Value::Uint(0));
        let mut fields = vec![
            ("header", header),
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
        let header = Header::decode(&cbor::encode(&f.required("header")?))?;
        let Header::Construction {
            goal,
            term,
            holes,
            deps,
        } = header
        else {
            return Err(Error::Invalid(
                "a sealed header that isn't a construction's",
            ));
        };
        if !holes.is_empty() || !deps.is_empty() {
            return Err(Error::Invalid("a sealed construction with holes or deps"));
        }
        let ciphertext = wire::to_bytes(f.required("ciphertext")?)?;
        let lock = wire::to_hash(&f.required("lock")?)?;
        let pay_to = f.optional("pay_to").map(wire::to_text).transpose()?;
        let proof = f.optional("proof").map(to_proof).transpose()?;
        f.finish()?;
        Sealed::new(goal, term, ciphertext, lock, pay_to, proof)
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
    /// The plaintext's digest is not the header's `term`.
    Term,
}

fn nonce() -> Nonce {
    Nonce::from([0; 12])
}

/// Seals `term`, a term for `goal`, under `key`, which must be fresh and random.
pub fn seal(key: &[u8; KEY_LEN], goal: Hash, term: &[u8]) -> Sealed {
    let term_hash = Hash::of(term);
    let mut sealed = Sealed {
        goal,
        term: term_hash,
        ciphertext: term.to_vec(),
        lock: Hash::of(key),
        pay_to: None,
        proof: None,
    };
    let aad = sealed.content_hash().to_multihash();
    let cipher = ChaCha20Poly1305::new(&(*key).into());
    match cipher.encrypt_inout_detached(&nonce(), &aad, sealed.ciphertext.as_mut_slice().into()) {
        Ok(tag) => sealed.ciphertext.extend_from_slice(&tag),
        Err(_) => sealed.ciphertext.clear(),
    }
    sealed
}

/// Opens `sealed` with `key`, as the construction the header commits to.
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
    let mut term = encrypted.to_vec();
    let aad = sealed.content_hash().to_multihash();
    ChaCha20Poly1305::new(&key.into())
        .decrypt_inout_detached(&nonce(), &aad, term.as_mut_slice().into(), &tag)
        .map_err(|_| OpenError::Tag)?;
    if Hash::of(&term) != sealed.term {
        return Err(OpenError::Term);
    }
    Ok(Construction {
        goal: sealed.goal,
        term,
        holes: Default::default(),
        deps: BTreeSet::new(),
    })
}

/// A requester's call to an arbiter, with the evidence of an exchange whose term failed.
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
        if e.kind() != DISPUTE {
            return Err(Error::Invalid("an exchange/v1 call that isn't a dispute"));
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

/// An arbiter's signed statement of whether the term of a sealed construction satisfies its goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ruling {
    pub request: Hash,
    pub construction: Hash,
    pub verdict: Verdict,
    pub arbiter: PublicKey,
    pub signature: [u8; SIGNATURE_LEN],
}

impl Ruling {
    fn unsigned_fields(&self) -> Vec<(&'static str, Value)> {
        vec![
            ("request", wire::hash(&self.request)),
            ("construction", wire::hash(&self.construction)),
            ("verdict", wire::text(self.verdict.as_str())),
            ("arbiter", wire::bytes(&self.arbiter.0)),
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
        fields.push(("signature", wire::bytes(&self.signature)));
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
        let arbiter = public_key_of(f.required("arbiter")?)?;
        let signature = wire::to_bytes(f.required("signature")?)?
            .try_into()
            .map_err(|_| Error::Invalid("a signature not 64 bytes long"))?;
        f.finish()?;
        Ok(Some(Ruling {
            request,
            construction,
            verdict,
            arbiter,
            signature,
        }))
    }
}

fn public_key_of(value: Value) -> Result<PublicKey, Error> {
    wire::to_bytes(value)?
        .try_into()
        .map(PublicKey)
        .map_err(|_| Error::Invalid("a public key not 32 bytes long"))
}

/// The fields of an `exchange/v1` result of kind `kind`, or `None` for any other result.
fn fields_of(outcome: &Outcome, kind: &str) -> Result<Option<Fields>, Error> {
    let Outcome::Extension(e) = outcome else {
        return Ok(None);
    };
    if e.namespace() != NAMESPACE {
        return Ok(None);
    }
    if e.kind() != SEALED && e.kind() != RULING {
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
        }
        Payload::Response(r) => {
            if Sealed::of(&r.result)?.is_some() && !signed_required {
                return Err(Error::Invalid(
                    "a sealed construction without signed/v1 required",
                ));
            }
            Ruling::of(&r.result)?;
        }
        Payload::Object(_) => {}
    }
    Ok(())
}

#[cfg(feature = "ed25519")]
pub use crypto::{accept_ruling, accept_sealed, arbitrate, sign_ruling, verify_ruling};
#[cfg(feature = "ed25519")]
pub use crypto::{Discard, Evidence};

#[cfg(feature = "ed25519")]
mod crypto {
    use super::{check, open, Dispute, Offer, OpenError, Ruling, Sealed, Verdict};
    use crate::error::Error;
    use crate::hash::Hash;
    use crate::message::{self, Call, Envelope, Mismatch, Outcome, Payload, Response};
    use crate::object::{Construction, Goal};
    use crate::signed::{self, PublicKey, Signed};
    use alloc::vec::Vec;

    pub fn sign_ruling(
        secret_key: &[u8; 32],
        request: Hash,
        construction: Hash,
        verdict: Verdict,
    ) -> Ruling {
        let mut ruling = Ruling {
            request,
            construction,
            verdict,
            arbiter: signed::public_key(secret_key),
            signature: [0; 64],
        };
        ruling.signature = signed::sign_bytes(secret_key, &ruling.signed_bytes());
        ruling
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
            requester_key: &[u8; 32],
            audience: Option<PublicKey>,
        ) -> Envelope {
            let mut envelope = Envelope::new(nonce, Payload::Call(Call::Solve(goal)));
            envelope.insert_extension(super::NAMESPACE.into(), self.encode(), true);
            signed::sign(&mut envelope, requester_key, audience, true);
            envelope
        }
    }

    impl Sealed {
        /// A response to `offer` carrying this sealed construction, signed by the solver.
        pub fn envelope(
            &self,
            offer: &Envelope,
            nonce: Vec<u8>,
            solver_key: &[u8; 32],
        ) -> Envelope {
            let audience = Signed::of(offer).ok().flatten().map(|s| s.key);
            let response = Response {
                request: offer.request_hash(),
                result: self.to_outcome(),
            };
            let mut envelope = Envelope::new(nonce, Payload::Response(response));
            signed::sign(&mut envelope, solver_key, audience, true);
            envelope
        }
    }

    impl Dispute {
        pub fn envelope(
            &self,
            nonce: Vec<u8>,
            requester_key: &[u8; 32],
            arbiter: PublicKey,
        ) -> Envelope {
            let mut envelope = Envelope::new(nonce, Payload::Call(self.to_call()));
            signed::sign(&mut envelope, requester_key, Some(arbiter), true);
            envelope
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Discard {
        Mismatch(Mismatch),
        Invalid(Error),
        /// A sealed construction for a goal other than the offer's.
        OtherGoal,
        /// A ruling about another exchange, or by another arbiter.
        OtherExchange,
        BadSignature,
    }

    /// The signer of `envelope`, by the conditions of signed/v1 other than its audience.
    fn signer(envelope: &Envelope) -> Option<PublicKey> {
        let audience = Signed::of(envelope).ok().flatten()?.audience;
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
        let Payload::Call(Call::Solve(goal)) = &offer.payload else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        if Offer::of(offer).map_err(Discard::Invalid)?.is_none() {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        }
        if sealed.goal != goal.content_hash() {
            return Err(Discard::OtherGoal);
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
        let arbiter = Offer::of(&offer).ok().flatten().and_then(|o| o.arbiter);
        if ruling.request != offer.request_hash()
            || ruling.construction != sealed.content_hash()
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
    pub fn arbitrate(dispute: &Envelope, arbiter: &PublicKey) -> Option<Evidence> {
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
            construction: sealed.content_hash(),
            opened: open(&sealed, &d.key),
        })
    }
}
