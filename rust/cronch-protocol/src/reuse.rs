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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lookup {
    pub identity: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Matches {
    pub constructions: BTreeSet<Hash>,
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
            Some(_) => Err(Error::Invalid("a reuse/v1 call that isn't a lookup")),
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
            Some(_) => Err(Error::Invalid("a reuse/v1 result that isn't matches")),
            None => Ok(None),
        }
    }
}

pub fn check(envelope: &Envelope) -> Result<(), Error> {
    match &envelope.payload {
        Payload::Call(call) => Lookup::of(call).map(|_| ()),
        Payload::Response(r) => Matches::of(&r.result).map(|_| ()),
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

fn ours(e: Option<&Extension>) -> Option<&Extension> {
    e.filter(|e| e.namespace() == NAMESPACE)
}

fn call_extension(call: &Call) -> Option<&Extension> {
    match call {
        Call::Extension(e) => Some(e),
        _ => None,
    }
}
