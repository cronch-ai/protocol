//! The `inclusion/v1` extension (spec/inclusion-v1.md): proofs that a root object's content hash
//! commits to a subject object, through a path of headers, and requests for them on `fetch`.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::header::Header;
use crate::message::{self, Call, Envelope, Mismatch, Outcome, Payload};
use crate::object::{decode_value, Object};
use crate::wire::{self, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::ToString;
use alloc::vec;
use alloc::vec::Vec;

/// The extension's namespace, its key in an envelope's `ext`.
pub const NAMESPACE: &str = "inclusion/v1";

/// The failure reason of a responder that holds the object but cannot prove its inclusion in
/// the requested root (spec/inclusion-v1.md, Section 4.4).
pub const NO_PROOF: &str = "inclusion/v1:no_proof";

/// A reference field of a header (spec/inclusion-v1.md, Section 3.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Field {
    Context,
    Deps,
    Goal,
    Holes,
}

impl Field {
    pub fn as_str(self) -> &'static str {
        match self {
            Field::Context => "context",
            Field::Deps => "deps",
            Field::Goal => "goal",
            Field::Holes => "holes",
        }
    }

    /// The content hashes this field of `header` refers to, or `None` if a header of its kind
    /// has no such field.
    fn refs(self, header: &Header) -> Option<Refs<'_>> {
        match (self, header) {
            (Field::Context, Header::Goal { context, .. })
            | (Field::Context, Header::Definition { context, .. }) => Some(Refs::Set(context)),
            (Field::Goal, Header::Construction { goal, .. }) => Some(Refs::One(goal)),
            (Field::Holes, Header::Construction { holes, .. }) => Some(Refs::Set(holes)),
            (Field::Deps, Header::Construction { deps, .. }) => Some(Refs::Set(deps)),
            _ => None,
        }
    }

    /// Whether the field may refer to an object of this kind (spec/inclusion-v1.md, Section 3.2).
    fn admits(self, header: &Header) -> bool {
        matches!(
            (self, header),
            (
                Field::Context,
                Header::Definition { .. } | Header::Construction { .. }
            ) | (Field::Goal | Field::Holes, Header::Goal { .. })
                | (Field::Deps, Header::Construction { .. })
        )
    }

    /// Every reference field, in the order in which `Proof::along` tries them.
    const ALL: [Field; 4] = [Field::Holes, Field::Goal, Field::Deps, Field::Context];
}

enum Refs<'a> {
    One(&'a Hash),
    Set(&'a BTreeSet<Hash>),
}

impl Refs<'_> {
    fn contains(&self, hash: &Hash) -> bool {
        match self {
            Refs::One(h) => *h == hash,
            Refs::Set(set) => set.contains(hash),
        }
    }
}

/// A header on a path, and the field of it that refers to the next object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub header: Header,
    pub field: Field,
}

/// A proof that a root's content hash commits to a subject: the links of the path from the
/// root, the subject's own header left out (spec/inclusion-v1.md, Section 3.1).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Proof {
    pub path: Vec<Link>,
}

/// A request, carried by a `fetch`, for the fetched object with a proof of its inclusion in
/// `root` (spec/inclusion-v1.md, Section 4.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub root: Hash,
}

/// Why a well-formed proof is invalid for a subject (spec/inclusion-v1.md, Section 3.3). Each
/// index is that of the failing link.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejection {
    /// The link's field is not one of its header's.
    NoSuchField(usize),
    /// Step 3.1 fails.
    NotReferenced(usize),
    /// Step 3.2 fails.
    WrongKind(usize),
    /// Step 4 fails.
    OtherRoot,
}

impl Proof {
    /// The proof along `chain`, from the root to the subject. `None` if an object does not
    /// refer to the next.
    pub fn along(chain: &[&Object]) -> Option<Proof> {
        let headers: Vec<Header> = chain.iter().map(|o| Header::from(*o)).collect();
        let mut path = Vec::new();
        for pair in headers.windows(2) {
            let [from, to] = pair else { return None };
            let next = to.content_hash();
            let field = Field::ALL
                .into_iter()
                .find(|f| f.admits(to) && f.refs(from).is_some_and(|refs| refs.contains(&next)))?;
            path.push(Link {
                header: from.clone(),
                field,
            });
        }
        Some(Proof { path })
    }

    /// Verifies the proof for `subject` (spec/inclusion-v1.md, Section 3.3), and returns its root.
    pub fn verify(&self, subject: &Header) -> Result<Hash, Rejection> {
        let mut next = subject;
        let mut next_hash = subject.content_hash();
        for (i, link) in self.path.iter().enumerate().rev() {
            let refs = link
                .field
                .refs(&link.header)
                .ok_or(Rejection::NoSuchField(i))?;
            if !refs.contains(&next_hash) {
                return Err(Rejection::NotReferenced(i));
            }
            if !link.field.admits(next) {
                return Err(Rejection::WrongKind(i));
            }
            next = &link.header;
            next_hash = next.content_hash();
        }
        Ok(next_hash)
    }

    /// Verifies the proof for `subject` with an expected root.
    pub fn verify_root(&self, subject: &Header, root: &Hash) -> Result<(), Rejection> {
        if self.verify(subject)? == *root {
            Ok(())
        } else {
            Err(Rejection::OtherRoot)
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    /// Reads a proof, refusing anything spec/inclusion-v1.md does not allow of one.
    pub fn decode(bytes: &[u8]) -> Result<Proof, Error> {
        Proof::from_value(decode_value(bytes)?)
    }

    fn to_value(&self) -> Value {
        let links = self
            .path
            .iter()
            .map(|link| {
                wire::map(vec![
                    ("header", link.header.to_value()),
                    ("field", wire::text(link.field.as_str())),
                ])
            })
            .collect();
        wire::map(vec![
            ("type", wire::text("inclusion_proof")),
            ("path", Value::Array(links)),
        ])
    }

    fn from_value(value: Value) -> Result<Proof, Error> {
        let mut f = Fields::of(value, "inclusion_proof")?;
        let path = wire::to_array(f.required("path")?)?
            .into_iter()
            .map(link)
            .collect::<Result<Vec<_>, _>>()?;
        f.finish()?;
        Ok(Proof { path })
    }
}

fn link(value: Value) -> Result<Link, Error> {
    let Value::Map(entries) = value else {
        return Err(Error::Invalid("a link isn't a map"));
    };
    let mut entries = BTreeMap::from_iter(entries);
    let header = entries
        .remove("header".as_bytes())
        .ok_or(Error::Missing("header"))?;
    let field = entries
        .remove("field".as_bytes())
        .ok_or(Error::Missing("field"))?;
    if !entries.is_empty() {
        return Err(Error::Invalid("a key a link doesn't have"));
    }
    let header = Header::from_value(header)?;
    let field = match wire::to_text(field)?.as_str() {
        "context" => Field::Context,
        "deps" => Field::Deps,
        "goal" => Field::Goal,
        "holes" => Field::Holes,
        _ => return Err(Error::Invalid("not a reference field")),
    };
    if field.refs(&header).is_none() {
        return Err(Error::Invalid("a field the link's header doesn't have"));
    }
    Ok(Link { header, field })
}

impl Request {
    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&wire::map(vec![
            ("type", wire::text("inclusion_request")),
            ("root", wire::hash(&self.root)),
        ]))
    }

    pub fn decode(bytes: &[u8]) -> Result<Request, Error> {
        let mut f = Fields::of(decode_value(bytes)?, "inclusion_request")?;
        let root = wire::to_hash(f.required("root")?)?;
        f.finish()?;
        Ok(Request { root })
    }

    /// A `fetch` for `subject` that carries this request as critical.
    pub fn fetch(&self, nonce: Vec<u8>, subject: Hash) -> Envelope {
        let mut envelope = Envelope::new(nonce, Payload::Call(Call::Fetch(subject)));
        envelope.ext.insert(NAMESPACE.to_string(), self.encode());
        envelope.critical.insert(NAMESPACE.to_string());
        envelope
    }
}

/// The header of a message's subject (spec/inclusion-v1.md, Section 5).
pub fn subject(envelope: &Envelope) -> Option<Header> {
    match &envelope.payload {
        Payload::Call(Call::Solve(goal)) => Some(goal.into()),
        Payload::Call(Call::Fetch(_)) => None,
        Payload::Response(r) => match &r.result {
            Outcome::Object(o) => Some(o.into()),
            Outcome::NotFound | Outcome::Failure(_) => None,
        },
        Payload::Object(o) => Some(o.into()),
    }
}

/// What a message carries under `inclusion/v1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Carried {
    Nothing,
    Request(Request),
    /// A proof, valid for the message's subject, and its root.
    Proof(Proof, Hash),
}

/// Why a receiver that implements `inclusion/v1` discards a message (spec/inclusion-v1.md,
/// Sections 4.3 and 6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The extension's data is not what this message may carry.
    Invalid(Error),
    /// A proof that is invalid for the message's subject.
    Unproven(Rejection),
    /// A response that the core requires the requester to discard.
    Mismatch(Mismatch),
}

/// Reads and checks a received message's `inclusion/v1` data (spec/inclusion-v1.md, Section 6).
pub fn check(envelope: &Envelope) -> Result<Carried, Discard> {
    let Some(data) = envelope.ext.get(NAMESPACE) else {
        return Ok(Carried::Nothing);
    };
    if let Payload::Call(Call::Fetch(_)) = envelope.payload {
        return Request::decode(data)
            .map(Carried::Request)
            .map_err(Discard::Invalid);
    }
    let subject = subject(envelope).ok_or(Discard::Invalid(Error::Invalid(
        "inclusion/v1 data on a message without a subject",
    )))?;
    let proof = Proof::decode(data).map_err(Discard::Invalid)?;
    let root = proof.verify(&subject).map_err(Discard::Unproven)?;
    Ok(Carried::Proof(proof, root))
}

/// Whether `response` proves its object's inclusion in the root that `request` names
/// (spec/inclusion-v1.md, Section 4.3). An `Err` means the requester discards the response.
pub fn included(request: &Envelope, response: &Envelope) -> Result<bool, Discard> {
    let Payload::Response(r) = &response.payload else {
        return Err(Discard::Mismatch(Mismatch::WrongKind));
    };
    message::accept(request, r).map_err(Discard::Mismatch)?;
    let Carried::Request(asked) = check(request)? else {
        return Ok(false);
    };
    match check(response)? {
        Carried::Proof(_, root) if root == asked.root => Ok(true),
        Carried::Proof(..) => Err(Discard::Unproven(Rejection::OtherRoot)),
        Carried::Nothing | Carried::Request(_) => Ok(false),
    }
}
