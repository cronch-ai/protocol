use super::{fields_of, is_party, to_uint, COMMIT, ENTRIES, ENTRY, HEAD, HEAD_PREFIX, NAMESPACE};
use super::{READ, REVEAL};
use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::message::{Call, Extension, Outcome};
use crate::object::{decode_value, Construction, Object};
use crate::signed::{Key, Signatures};
use crate::wire::{self, Fields};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

const DEFAULT_CLOCK: u8 = 3;

/// The terms of a log: its host, its reveal deadline, and the quantum of its clock, 10^-`clock`
/// seconds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Terms {
    pub host: Key,
    pub reveal: u64,
    pub clock: u8,
}

impl Terms {
    pub fn new(host: Key, reveal: u64, clock: u8) -> Option<Terms> {
        (reveal >= 1 && clock <= 9).then_some(Terms {
            host,
            reveal,
            clock,
        })
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut entries = vec![
            ("host", self.host.as_value()),
            ("reveal", Value::Uint(self.reveal)),
        ];
        if self.clock != DEFAULT_CLOCK {
            let clock = [b'e', b'0' + self.clock];
            entries.push(("clock", Value::Text(clock.to_vec())));
        }
        cbor::encode(&wire::map(entries))
    }

    pub fn decode(bytes: &[u8]) -> Result<Terms, Error> {
        let mut f = match decode_value(bytes)? {
            Value::Map(entries) => Fields::untyped(entries),
            _ => return Err(Error::Invalid("terms that aren't a map")),
        };
        let host = Key::from_value(f.required("host")?)?;
        let reveal = to_uint(f.required("reveal")?)?;
        let clock = match f.optional("clock").map(wire::to_text).transpose()? {
            None => DEFAULT_CLOCK,
            Some(text) => match text.as_bytes() {
                [b'e', d @ b'0'..=b'9'] if *d - b'0' != DEFAULT_CLOCK => *d - b'0',
                _ => return Err(Error::Invalid("a clock that isn't e0 to e9, or is e3")),
            },
        };
        f.finish()?;
        Terms::new(host, reveal, clock).ok_or(Error::Invalid("a reveal deadline of zero"))
    }
}

/// One entry of a log: the host's time when it appended `body`, and the hash of the entry before.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub time: u64,
    pub body: Vec<u8>,
    pub prev: Option<Hash>,
}

impl Entry {
    fn extension(&self) -> Extension {
        let mut fields = vec![
            ("time", Value::Uint(self.time)),
            ("body", wire::bytes(&self.body)),
        ];
        fields.extend(self.prev.as_ref().map(|p| ("prev", wire::hash(p))));
        Extension::known(ENTRY, fields)
    }

    fn from_fields(mut f: Fields) -> Result<Entry, Error> {
        let time = to_uint(f.required("time")?)?;
        let body = wire::to_bytes(f.required("body")?)?;
        let prev = f.optional("prev").map(|p| wire::to_hash(&p)).transpose()?;
        f.finish()?;
        Ok(Entry { time, body, prev })
    }

    /// The entry after this one, for `body` received at `time`.
    pub fn next(&self, time: u64, body: Vec<u8>) -> Entry {
        Entry {
            time,
            body,
            prev: Some(self.hash()),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.extension().to_value())
    }

    pub fn decode(bytes: &[u8]) -> Result<Entry, Error> {
        Entry::from_fields(Fields::of(decode_value(bytes)?, ENTRY)?)
    }

    pub fn hash(&self) -> Hash {
        Hash::of(&self.encode())
    }

    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(self.extension())
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Entry>, Error> {
        fields_of(outcome, ENTRY)?
            .map(Entry::from_fields)
            .transpose()
    }
}

/// The reader of the `exchange/v1` call of kind `kind`, or `None` for any other call.
fn call_fields(call: &Call, kind: &str) -> Option<Fields> {
    match call {
        Call::Extension(e) if e.namespace() == NAMESPACE && e.kind() == kind => Some(e.reader()),
        _ => None,
    }
}

/// A digest of a reveal, sent to a log's host before the reveal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Commit {
    pub log: Hash,
    pub digest: Hash,
}

impl Commit {
    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            COMMIT,
            vec![
                ("log", wire::hash(&self.log)),
                ("digest", wire::hash(&self.digest)),
            ],
        ))
    }

    pub fn of(call: &Call) -> Result<Option<Commit>, Error> {
        let Some(mut f) = call_fields(call, COMMIT) else {
            return Ok(None);
        };
        let log = wire::to_hash(&f.required("log")?)?;
        let digest = wire::to_hash(&f.required("digest")?)?;
        f.finish()?;
        Ok(Some(Commit { log, digest }))
    }
}

/// A party's construction for a goal, sent to a log's host after its commit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reveal {
    pub log: Hash,
    pub party: String,
    pub goal: Hash,
    pub construction: Construction,
}

impl Reveal {
    fn extension(&self) -> Option<Extension> {
        let construction = cbor::decode(&Object::Construction(self.construction.clone()).encode())?;
        Some(Extension::known(
            REVEAL,
            vec![
                ("log", wire::hash(&self.log)),
                ("party", wire::text(&self.party)),
                ("goal", wire::hash(&self.goal)),
                ("construction", construction),
            ],
        ))
    }

    /// `None` if the party is not a decentralized identifier, or the construction is not well
    /// formed.
    pub fn to_call(&self) -> Option<Call> {
        is_party(&self.party)
            .then(|| self.extension())
            .flatten()
            .map(Call::Extension)
    }

    /// What a commit to this reveal holds.
    pub fn digest(&self) -> Option<Hash> {
        Some(Hash::of(&cbor::encode(&self.extension()?.to_value())))
    }

    pub fn of(call: &Call) -> Result<Option<Reveal>, Error> {
        let Some(mut f) = call_fields(call, REVEAL) else {
            return Ok(None);
        };
        let log = wire::to_hash(&f.required("log")?)?;
        let party = wire::to_text(f.required("party")?)?;
        let goal = wire::to_hash(&f.required("goal")?)?;
        let construction = Construction::decode(&cbor::encode(&f.required("construction")?))?;
        f.finish()?;
        if !is_party(&party) {
            return Err(Error::Invalid("a party that isn't a DID"));
        }
        Ok(Some(Reveal {
            log,
            party,
            goal,
            construction,
        }))
    }
}

/// A witness's signed statement that a log has `size` entries, the last with the hash `entry`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Head {
    pub log: Hash,
    pub size: u64,
    pub entry: Hash,
    pub witness: Key,
    pub signature: Signatures,
}

impl Head {
    fn unsigned_fields(&self) -> Vec<(&'static str, Value)> {
        vec![
            ("log", wire::hash(&self.log)),
            ("size", Value::Uint(self.size)),
            ("entry", wire::hash(&self.entry)),
            ("witness", self.witness.as_value()),
        ]
    }

    pub fn signed_bytes(&self) -> Vec<u8> {
        let mut fields = self.unsigned_fields();
        fields.push(("type", wire::text(HEAD)));
        let mut out = HEAD_PREFIX.to_vec();
        out.extend_from_slice(&cbor::encode(&wire::map(fields)));
        out
    }

    pub fn to_call(&self) -> Call {
        let mut fields = self.unsigned_fields();
        fields.push(("signature", self.signature.as_value()));
        Call::Extension(Extension::known(HEAD, fields))
    }

    pub fn of(call: &Call) -> Result<Option<Head>, Error> {
        let Some(mut f) = call_fields(call, HEAD) else {
            return Ok(None);
        };
        let log = wire::to_hash(&f.required("log")?)?;
        let size = to_uint(f.required("size")?)?;
        let entry = wire::to_hash(&f.required("entry")?)?;
        let witness = Key::from_value(f.required("witness")?)?;
        let signature = Signatures::from_value(f.required("signature")?)?;
        f.finish()?;
        if size == 0 || !witness.same_algorithms(&signature) {
            return Err(Error::Invalid(
                "a head of no entries, or signed for other algorithms than its key's",
            ));
        }
        Ok(Some(Head {
            log,
            size,
            entry,
            witness,
            signature,
        }))
    }
}

/// A party's request for the entries of the log `log`, from the position `from`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Read {
    pub log: Hash,
    pub from: u64,
}

impl Read {
    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            READ,
            vec![
                ("log", wire::hash(&self.log)),
                ("from", Value::Uint(self.from)),
            ],
        ))
    }

    pub fn of(call: &Call) -> Result<Option<Read>, Error> {
        let Some(mut f) = call_fields(call, READ) else {
            return Ok(None);
        };
        let log = wire::to_hash(&f.required("log")?)?;
        let from = to_uint(f.required("from")?)?;
        f.finish()?;
        Ok(Some(Read { log, from }))
    }
}

/// A host's answer to a read: the encodings of the entries of `log` at positions `from` on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entries {
    pub log: Hash,
    pub from: u64,
    pub entries: Vec<Vec<u8>>,
}

impl Entries {
    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(Extension::known(
            ENTRIES,
            vec![
                ("log", wire::hash(&self.log)),
                ("from", Value::Uint(self.from)),
                (
                    "entries",
                    Value::Array(self.entries.iter().map(|e| wire::bytes(e)).collect()),
                ),
            ],
        ))
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Entries>, Error> {
        let Some(mut f) = fields_of(outcome, ENTRIES)? else {
            return Ok(None);
        };
        let log = wire::to_hash(&f.required("log")?)?;
        let from = to_uint(f.required("from")?)?;
        let entries = wire::to_array(f.required("entries")?)?
            .into_iter()
            .map(wire::to_bytes)
            .collect::<Result<Vec<_>, _>>()?;
        f.finish()?;
        Ok(Some(Entries { log, from, entries }))
    }
}

#[cfg(feature = "crypto")]
pub use crypto::{accept_entries, accept_entry, payout, read, sign_head, verify_head};
#[cfg(feature = "crypto")]
pub use crypto::{Item, Log, LogError, Payment, Payout};

#[cfg(feature = "crypto")]
mod crypto {
    use super::super::crypto::signer;
    use super::super::{check, Discard, Offer, Posting};
    use super::{Commit, Entries, Entry, Head, Read, Reveal, Terms};
    use crate::hash::Hash;
    use crate::message::{self, Call, Envelope, Mismatch, Payload};
    use crate::object::Object;
    use crate::signed::Key;
    use crate::signed::{self, SecretKey, Signatures};
    use alloc::boxed::Box;
    use alloc::collections::BTreeMap;
    use alloc::string::String;
    use alloc::vec::Vec;

    pub fn sign_head(secret_key: &SecretKey, log: Hash, size: u64, entry: Hash) -> Option<Head> {
        let witness = signed::public_key(secret_key);
        let mut head = Head {
            log,
            size,
            entry,
            witness,
            signature: Signatures::placeholder(&witness),
        };
        head.signature = signed::sign_bytes(secret_key, &head.signed_bytes())?;
        Some(head)
    }

    /// Whether `head` verifies against `entries`, the first entries of a log.
    pub fn verify_head(head: &Head, entries: &[Entry]) -> bool {
        let last = usize::try_from(head.size)
            .ok()
            .and_then(|size| entries.get(size.checked_sub(1)?));
        entries.first().map(Entry::hash) == Some(head.log)
            && last.map(Entry::hash) == Some(head.entry)
            && signed::verify_bytes(&head.witness, &head.signed_bytes(), &head.signature)
    }

    /// What an entry's body holds.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum Item {
        Terms,
        Bounty {
            goal: Hash,
            unit: String,
            amount: u64,
            posting: Posting,
        },
        Commit(Hash),
        /// A reveal, and its digest.
        Reveal(Reveal, Hash),
        Head(Box<Head>),
    }

    /// A log that a reader accepts.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Log {
        pub name: Hash,
        pub terms: Terms,
        pub entries: Vec<Entry>,
        pub items: Vec<Item>,
    }

    /// Why a reader rejects a log.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum LogError {
        /// An entry that is not an entry.
        Entry,
        /// A first entry with a `prev`, or whose body is not terms.
        Terms,
        /// A `prev` that is not the hash of the entry before.
        Chain,
        /// A time less than that of the entry before.
        Time,
        /// A body that the host could not have appended.
        Body,
    }

    fn item(body: &[u8], name: &Hash, before: &[Entry]) -> Option<Item> {
        let envelope = Envelope::decode(body).ok()?;
        check(&envelope).ok()?;
        let Payload::Call(call) = &envelope.payload else {
            return None;
        };
        let (item, log) = if let Some(offer) = Offer::of(&envelope).ok()? {
            let (Call::Solve(goal), Some(posting)) = (call, offer.posting()) else {
                return None;
            };
            signer(&envelope)?;
            let (unit, amount) = offer.price().first_key_value()?;
            let item = Item::Bounty {
                goal: Object::Goal(goal.clone()).content_hash(),
                unit: unit.clone(),
                amount: *amount,
                posting: posting.clone(),
            };
            (item, posting.log)
        } else if let Some(commit) = Commit::of(call).ok()? {
            (Item::Commit(commit.digest), commit.log)
        } else if let Some(reveal) = Reveal::of(call).ok()? {
            let (digest, log) = (reveal.digest()?, reveal.log);
            (Item::Reveal(reveal, digest), log)
        } else {
            let head = Head::of(call).ok()??;
            if !verify_head(&head, before) {
                return None;
            }
            let log = head.log;
            (Item::Head(Box::new(head)), log)
        };
        (log == *name).then_some(item)
    }

    /// Reads the encodings of a log's entries, in order.
    pub fn read(encodings: &[Vec<u8>]) -> Result<Log, LogError> {
        let mut entries: Vec<Entry> = Vec::new();
        for bytes in encodings {
            entries.push(Entry::decode(bytes).map_err(|_| LogError::Entry)?);
        }
        let first = entries.first().ok_or(LogError::Terms)?;
        let terms = match first.prev {
            None => Terms::decode(&first.body).map_err(|_| LogError::Terms)?,
            Some(_) => return Err(LogError::Terms),
        };
        let name = first.hash();
        let mut items = alloc::vec![Item::Terms];
        for at in 1..entries.len() {
            let (before, entry) = (&entries[at - 1], &entries[at]);
            if entry.prev != Some(before.hash()) {
                return Err(LogError::Chain);
            }
            if entry.time < before.time {
                return Err(LogError::Time);
            }
            items.push(item(&entry.body, &name, &entries[..at]).ok_or(LogError::Body)?);
        }
        Ok(Log {
            name,
            terms,
            entries,
            items,
        })
    }

    /// The entry that `response` answers `call` with, if the sender of `call` would not discard
    /// it.
    pub fn accept_entry(call: &Envelope, response: &Envelope) -> Result<Option<Entry>, Discard> {
        let Payload::Response(r) = &response.payload else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        let outcome = message::accept(call, r).map_err(Discard::Mismatch)?;
        let Some(entry) = Entry::of(outcome).map_err(Discard::Invalid)? else {
            return Ok(None);
        };
        let posted = match &call.payload {
            Payload::Call(Call::Solve(_)) => Offer::of(call)
                .ok()
                .flatten()
                .is_some_and(|o| o.posting().is_some()),
            Payload::Call(c) => {
                Commit::of(c).ok().flatten().is_some()
                    || Reveal::of(c).ok().flatten().is_some()
                    || Head::of(c).ok().flatten().is_some()
            }
            _ => false,
        };
        if !posted || entry.body != call.encode() {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        }
        if signer(response).is_none() {
            return Err(Discard::BadSignature);
        }
        Ok(Some(entry))
    }

    /// The entries that `response` answers the read `call` with, if a reader of a log whose host
    /// has the key `host` would not discard them.
    pub fn accept_entries(
        call: &Envelope,
        response: &Envelope,
        host: &Key,
    ) -> Result<Option<Entries>, Discard> {
        let Payload::Response(r) = &response.payload else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        let outcome = message::accept(call, r).map_err(Discard::Mismatch)?;
        let Some(entries) = Entries::of(outcome).map_err(Discard::Invalid)? else {
            return Ok(None);
        };
        let Payload::Call(c) = &call.payload else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        let Some(read) = Read::of(c).ok().flatten() else {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        };
        let first_is_other = read.from == 0
            && entries
                .entries
                .first()
                .is_some_and(|e| Hash::of(e) != read.log);
        if entries.log != read.log || entries.from != read.from || first_is_other {
            return Err(Discard::Mismatch(Mismatch::WrongKind));
        }
        if signer(response).as_ref() != Some(host) {
            return Err(Discard::BadSignature);
        }
        Ok(Some(entries))
    }

    /// What one paid answer is paid: the position of its commit, its party, its effort, and its
    /// amount in the price's unit.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Payment {
        pub order: usize,
        pub party: String,
        pub effort: u64,
        pub amount: u64,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum Payout {
        Open,
        /// No answers closed the goal within the bounty's expiry: the price goes back.
        Expired,
        /// The bounty closed at `closed`. With no effort among the payments, the price goes back.
        Settled {
            closed: u64,
            payments: Vec<Payment>,
        },
    }

    struct Answer<'a> {
        order: usize,
        time: u64,
        revealed: u64,
        reveal: &'a Reveal,
        holes: &'a [Hash],
    }

    struct Closed {
        answer: usize,
        opened: u64,
        at: u64,
        holes: Vec<Closed>,
    }

    /// The accepted answers of `log`, in order. `accepted` gives the holes of each, by the
    /// position of its reveal.
    fn answers<'a>(log: &'a Log, accepted: &'a BTreeMap<usize, Vec<Hash>>) -> Vec<Answer<'a>> {
        let mut out = Vec::new();
        for (order, item) in log.items.iter().enumerate() {
            let Item::Commit(digest) = item else {
                continue;
            };
            let reveal = (order + 1..log.items.len()).find_map(|at| match &log.items[at] {
                Item::Reveal(r, d) if d == digest => Some((at, r)),
                _ => None,
            });
            let Some((at, reveal)) = reveal else {
                continue;
            };
            let (time, revealed) = (log.entries[order].time, log.entries[at].time);
            let (true, Some(holes)) = (revealed - time <= log.terms.reveal, accepted.get(&at))
            else {
                continue;
            };
            out.push(Answer {
                order,
                time,
                revealed,
                reveal,
                holes,
            });
        }
        out
    }

    /// The first answer of the opening of `goal` at `opened`, below the openings of `above`.
    fn first(
        answers: &[Answer],
        goal: &Hash,
        opened: u64,
        above: &mut Vec<Hash>,
    ) -> Option<Closed> {
        above.push(*goal);
        let mut best: Option<Closed> = None;
        for (index, a) in answers.iter().enumerate() {
            if a.reveal.goal != *goal
                || a.time < opened
                || a.holes.iter().any(|h| above.contains(h))
            {
                continue;
            }
            let holes: Option<Vec<Closed>> = a
                .holes
                .iter()
                .map(|h| first(answers, h, a.revealed, above))
                .collect();
            let Some(holes) = holes else {
                continue;
            };
            let at = holes.iter().map(|h| h.at).fold(a.time, u64::max);
            if best.as_ref().is_none_or(|b| at < b.at) {
                best = Some(Closed {
                    answer: index,
                    opened,
                    at,
                    holes,
                });
            }
        }
        above.pop();
        best
    }

    fn efforts(c: &Closed, answers: &[Answer], holder: &str, out: &mut BTreeMap<usize, u64>) {
        let a = &answers[c.answer];
        let own = if a.reveal.party == holder {
            0
        } else {
            a.time - c.opened
        };
        *out.entry(c.answer).or_insert(0) += own;
        for hole in &c.holes {
            efforts(hole, answers, holder, out);
        }
    }

    /// The payout of the bounty whose offer is at `position` in `log`, as of the log's last
    /// entry. `accepted` holds, by the position of its reveal, the holes of each answer that the
    /// requester's checkers accept. `None` if no bounty is at `position`.
    pub fn payout(
        log: &Log,
        position: usize,
        accepted: &BTreeMap<usize, Vec<Hash>>,
    ) -> Option<Payout> {
        let Item::Bounty {
            goal,
            amount,
            posting,
            ..
        } = log.items.get(position)?
        else {
            return None;
        };
        let opened = log.entries[position].time;
        let now = log.entries.last()?.time;
        let deadline = log.terms.reveal;
        let expires = posting.expiry.map(|e| opened.saturating_add(e));
        let answers = answers(log, accepted);
        let in_time = first(&answers, goal, opened, &mut Vec::new())
            .filter(|c| expires.is_none_or(|x| c.at <= x));
        let closed = match in_time {
            Some(c) if now > c.at.saturating_add(deadline) => c,
            Some(_) => return Some(Payout::Open),
            None if expires.is_some_and(|x| now > x.saturating_add(deadline)) => {
                return Some(Payout::Expired)
            }
            None => return Some(Payout::Open),
        };
        let mut by_answer = BTreeMap::new();
        efforts(&closed, &answers, &posting.holder, &mut by_answer);
        let total: u128 = by_answer.values().map(|e| u128::from(*e)).sum();
        let share = |effort: u64| u128::from(*amount) * u128::from(effort);
        let mut payments: Vec<Payment> = by_answer
            .iter()
            .map(|(index, effort)| Payment {
                order: answers[*index].order,
                party: answers[*index].reveal.party.clone(),
                effort: *effort,
                amount: share(*effort).checked_div(total).unwrap_or(0) as u64,
            })
            .collect();
        if total > 0 {
            let paid: u64 = payments.iter().map(|p| p.amount).sum();
            let mut by_remainder: Vec<usize> = (0..payments.len()).collect();
            by_remainder.sort_by_key(|i| core::cmp::Reverse(share(payments[*i].effort) % total));
            for i in by_remainder.into_iter().take((*amount - paid) as usize) {
                payments[i].amount += 1;
            }
        }
        Some(Payout::Settled {
            closed: closed.at,
            payments,
        })
    }
}
