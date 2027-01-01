use crate::error::Error;
use crate::hash::Hash;
use crate::message::{self, Call, Envelope, Extension, Mismatch, Outcome, Payload, Response};
use crate::wire;
use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "reuse/v1";
pub const LOOKUP: &str = "reuse/v1:lookup";
pub const MATCHES: &str = "reuse/v1:matches";
pub const RECEIPTS: &str = "reuse/v1:receipts";
pub const FOUND: &str = "reuse/v1:found";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lookup {
    pub identity: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Matches {
    pub constructions: BTreeSet<Hash>,
}

/// A request for the check receipts of one checker on one construction against one goal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Receipts {
    pub construction: Hash,
    pub goal: Hash,
    pub checker: Hash,
}

/// The content hashes of the check receipts that answer a `Receipts`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Found {
    pub receipts: BTreeSet<Hash>,
}

impl Lookup {
    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            LOOKUP,
            vec![("identity", wire::hash(&self.identity))],
        ))
    }

    pub fn envelope(&self, nonce: Vec<u8>) -> Envelope {
        Envelope::new(nonce, Payload::Call(self.to_call()))
    }

    pub fn of(call: &Call) -> Result<Option<Lookup>, Error> {
        match ours(call_extension(call)) {
            Some(e) if e.kind() == LOOKUP => {
                let mut f = e.reader();
                let identity = wire::to_hash(&f.required("identity")?)?;
                f.finish()?;
                Ok(Some(Lookup { identity }))
            }
            Some(e) if e.kind() == RECEIPTS => Ok(None),
            Some(_) => Err(Error::Invalid(
                "a reuse/v1 call that isn't a lookup or receipts",
            )),
            None => Ok(None),
        }
    }
}

impl Matches {
    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(Extension::known(
            MATCHES,
            vec![("constructions", wire::hash_set(&self.constructions))],
        ))
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Matches>, Error> {
        let e = match outcome {
            Outcome::Extension(e) => Some(e),
            _ => None,
        };
        match ours(e) {
            Some(e) if e.kind() == MATCHES => {
                let mut f = e.reader();
                let constructions = wire::to_hash_set(f.required("constructions")?)?;
                f.finish()?;
                Ok(Some(Matches { constructions }))
            }
            Some(e) if e.kind() == FOUND => Ok(None),
            Some(_) => Err(Error::Invalid(
                "a reuse/v1 result that isn't matches or found",
            )),
            None => Ok(None),
        }
    }
}

impl Receipts {
    pub fn to_call(&self) -> Call {
        Call::Extension(Extension::known(
            RECEIPTS,
            vec![
                ("construction", wire::hash(&self.construction)),
                ("goal", wire::hash(&self.goal)),
                ("checker", wire::hash(&self.checker)),
            ],
        ))
    }

    pub fn envelope(&self, nonce: Vec<u8>) -> Envelope {
        Envelope::new(nonce, Payload::Call(self.to_call()))
    }

    pub fn of(call: &Call) -> Result<Option<Receipts>, Error> {
        match ours(call_extension(call)) {
            Some(e) if e.kind() == RECEIPTS => {
                let mut f = e.reader();
                let construction = wire::to_hash(&f.required("construction")?)?;
                let goal = wire::to_hash(&f.required("goal")?)?;
                let checker = wire::to_hash(&f.required("checker")?)?;
                f.finish()?;
                Ok(Some(Receipts {
                    construction,
                    goal,
                    checker,
                }))
            }
            _ => Lookup::of(call).map(|_| None),
        }
    }
}

impl Found {
    pub fn to_outcome(&self) -> Outcome {
        Outcome::Extension(Extension::known(
            FOUND,
            vec![("receipts", wire::hash_set(&self.receipts))],
        ))
    }

    pub fn of(outcome: &Outcome) -> Result<Option<Found>, Error> {
        let e = match outcome {
            Outcome::Extension(e) => Some(e),
            _ => None,
        };
        match ours(e) {
            Some(e) if e.kind() == FOUND => {
                let mut f = e.reader();
                let receipts = wire::to_hash_set(f.required("receipts")?)?;
                f.finish()?;
                Ok(Some(Found { receipts }))
            }
            _ => Matches::of(outcome).map(|_| None),
        }
    }
}

pub fn check(envelope: &Envelope) -> Result<(), Error> {
    match &envelope.payload {
        Payload::Call(call) => Receipts::of(call).map(|_| ()),
        Payload::Response(r) => Found::of(&r.result).map(|_| ()),
        Payload::Object(_) => Ok(()),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    Mismatch(Mismatch),
    Invalid(Error),
}

pub fn accept(request: &Envelope, response: &Response) -> Result<Option<Matches>, Discard> {
    let Payload::Call(call) = &request.payload else {
        return Err(Discard::Mismatch(Mismatch::NotACall));
    };
    if Lookup::of(call).map_err(Discard::Invalid)?.is_none() {
        return Err(Discard::Mismatch(Mismatch::NotACall));
    }
    match message::accept(request, response).map_err(Discard::Mismatch)? {
        Outcome::Failure(_) => Ok(None),
        outcome => match Matches::of(outcome).map_err(Discard::Invalid)? {
            Some(matches) => Ok(Some(matches)),
            None => Err(Discard::Mismatch(Mismatch::WrongKind)),
        },
    }
}

/// The check receipts that `response` lists in answer to the `receipts` call `request`, or `None`
/// for a failure.
pub fn accept_receipts(request: &Envelope, response: &Response) -> Result<Option<Found>, Discard> {
    let Payload::Call(call) = &request.payload else {
        return Err(Discard::Mismatch(Mismatch::NotACall));
    };
    if Receipts::of(call).map_err(Discard::Invalid)?.is_none() {
        return Err(Discard::Mismatch(Mismatch::NotACall));
    }
    match message::accept(request, response).map_err(Discard::Mismatch)? {
        Outcome::Failure(_) => Ok(None),
        outcome => match Found::of(outcome).map_err(Discard::Invalid)? {
            Some(found) => Ok(Some(found)),
            None => Err(Discard::Mismatch(Mismatch::WrongKind)),
        },
    }
}

fn ours(e: Option<&Extension>) -> Option<&Extension> {
    e.filter(|e| e.namespace() == NAMESPACE)
}

fn call_extension(call: &Call) -> Option<&Extension> {
    match call {
        Call::Extension(e) => Some(e),
        _ => None,
    }
}
