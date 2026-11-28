//! The `inclusion/v1` extension: proofs that an object is part of another object, and requests
//! for such proofs.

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

pub const NAMESPACE: &str = "inclusion/v1";

/// The failure reason for a `fetch` whose object the responder has but cannot prove to be part
/// of the requested root.
pub const NO_PROOF: &str = "inclusion/v1:no_proof";

/// A header field that holds the content hashes of other objects.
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

    /// The hashes this field holds in `header`, or `None` if `header` has no such field.
    fn hashes(self, header: &Header) -> Option<Hashes<'_>> {
        match (self, header) {
            (Field::Context, Header::Goal { context, .. })
            | (Field::Context, Header::Definition { context, .. }) => Some(Hashes::Set(context)),
            (Field::Goal, Header::Construction { goal, .. }) => Some(Hashes::One(goal)),
            (Field::Holes, Header::Construction { holes, .. }) => Some(Hashes::Set(holes)),
            (Field::Deps, Header::Construction { deps, .. }) => Some(Hashes::Set(deps)),
            _ => None,
        }
    }

    /// Whether this field can hold the hash of an object of `child`'s kind.
    fn can_hold(self, child: &Header) -> bool {
        matches!(
            (self, child),
            (
                Field::Context,
                Header::Definition { .. } | Header::Construction { .. }
            ) | (Field::Goal | Field::Holes, Header::Goal { .. })
                | (Field::Deps, Header::Construction { .. })
        )
    }

    const ALL: [Field; 4] = [Field::Holes, Field::Goal, Field::Deps, Field::Context];
}

enum Hashes<'a> {
    One(&'a Hash),
    Set(&'a BTreeSet<Hash>),
}

impl Hashes<'_> {
    fn contains(&self, hash: &Hash) -> bool {
        match self {
            Hashes::One(h) => *h == hash,
            Hashes::Set(set) => set.contains(hash),
        }
    }
}

/// One step of a path: a header, and the field in it that holds the next object's hash.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub header: Header,
    pub field: Field,
}

/// A proof that a subject is part of a root: the headers from the root down to the subject's
/// parent. The subject's own header is not included.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Proof {
    pub path: Vec<Link>,
}

/// Asks the responder to a `fetch` to prove that the fetched object is part of `root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Request {
    pub root: Hash,
}

/// Why `Proof::verify` rejects a proof. Each index is the position of the failing link.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejection {
    FieldNotInHeader(usize),
    HashNotInField(usize),
    WrongKind(usize),
    WrongRoot,
}

impl Proof {
    /// Builds the proof for `chain`, which runs from the root to the subject. Returns `None` if
    /// some object in `chain` does not hold the hash of the object after it.
    pub fn from_chain(chain: &[&Object]) -> Option<Proof> {
        let headers: Vec<Header> = chain.iter().map(|o| Header::from(*o)).collect();
        let path = headers
            .windows(2)
            .map(|pair| {
                let (parent, child) = (&pair[0], &pair[1]);
                let child_hash = child.content_hash();
                let field = Field::ALL.into_iter().find(|f| {
                    f.can_hold(child) && f.hashes(parent).is_some_and(|h| h.contains(&child_hash))
                })?;
                Some(Link {
                    header: parent.clone(),
                    field,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Proof { path })
    }

    /// Checks the proof against `subject` and returns the content hash of the root.
    pub fn verify(&self, subject: &Header) -> Result<Hash, Rejection> {
        let mut child = subject;
        for (i, link) in self.path.iter().enumerate().rev() {
            let hashes = link
                .field
                .hashes(&link.header)
                .ok_or(Rejection::FieldNotInHeader(i))?;
            if !hashes.contains(&child.content_hash()) {
                return Err(Rejection::HashNotInField(i));
            }
            if !link.field.can_hold(child) {
                return Err(Rejection::WrongKind(i));
            }
            child = &link.header;
        }
        Ok(child.content_hash())
    }

    /// Checks the proof against `subject` and the expected `root`.
    pub fn verify_root(&self, subject: &Header, root: &Hash) -> Result<(), Rejection> {
        if self.verify(subject)? == *root {
            Ok(())
        } else {
            Err(Rejection::WrongRoot)
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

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
        return Err(Error::Invalid("a link has an unknown key"));
    }
    let header = Header::from_value(header)?;
    let field = match wire::to_text(field)?.as_str() {
        "context" => Field::Context,
        "deps" => Field::Deps,
        "goal" => Field::Goal,
        "holes" => Field::Holes,
        _ => return Err(Error::Invalid("unknown link field")),
    };
    if field.hashes(&header).is_none() {
        return Err(Error::Invalid("link field not in its header"));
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
        let root = wire::to_hash(&f.required("root")?)?;
        f.finish()?;
        Ok(Request { root })
    }

    /// A `fetch` for `subject` carrying this request, marked critical.
    pub fn fetch(&self, nonce: Vec<u8>, subject: Hash) -> Envelope {
        let mut envelope = Envelope::new(nonce, Payload::Call(Call::Fetch(subject)));
        envelope.ext.insert(NAMESPACE.to_string(), self.encode());
        envelope.critical.insert(NAMESPACE.to_string());
        envelope
    }
}

/// The header of the object a message carries: a solve's goal, a response's object, or a
/// delivered object. `None` for a fetch or a response without an object.
pub fn subject(envelope: &Envelope) -> Option<Header> {
    match &envelope.payload {
        Payload::Call(Call::Solve(goal)) => Some(goal.into()),
        Payload::Call(Call::Fetch(_) | Call::Extension(_)) => None,
        Payload::Response(r) => match &r.result {
            Outcome::Object(o) => Some(o.into()),
            Outcome::NotFound | Outcome::Failure(_) | Outcome::Extension(_) => None,
        },
        Payload::Object(o) => Some(o.into()),
    }
}

/// The `inclusion/v1` data of a received message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Carried {
    Nothing,
    Request(Request),
    /// A proof that holds for the message's object, and the content hash of its root.
    Proof(Proof, Hash),
}

/// Why a receiver discards a message because of its `inclusion/v1` data.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The data is malformed, or on a message that cannot carry it.
    Invalid(Error),
    /// The proof does not hold for the message's object.
    Unproven(Rejection),
    /// The response does not answer the request.
    Mismatch(Mismatch),
}

/// Reads a received message's `inclusion/v1` data, and verifies any proof in it.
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
        "inclusion/v1 data on a message without an object",
    )))?;
    let proof = Proof::decode(data).map_err(Discard::Invalid)?;
    let root = proof.verify(&subject).map_err(Discard::Unproven)?;
    Ok(Carried::Proof(proof, root))
}

/// Whether `response` proves that its object is part of the root `request` asked about.
/// `Ok(false)` if either message has no `inclusion/v1` data; `Err` if the requester must
/// discard the response.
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
        Carried::Proof(..) => Err(Discard::Unproven(Rejection::WrongRoot)),
        Carried::Nothing | Carried::Request(_) => Ok(false),
    }
}
