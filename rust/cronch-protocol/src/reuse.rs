//! The `reuse/v1` extension: identity hashes, under which equivalent goals coincide, and a call
//! that asks a node for the constructions it knows for goals with a given identity hash.

use crate::error::Error;
use crate::hash::Hash;
use crate::message::{self, Call, Envelope, Extension, Mismatch, Outcome, Payload, Response};
use crate::object::Goal;
use crate::wire;
use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

pub const NAMESPACE: &str = "reuse/v1";
pub const LOOKUP: &str = "reuse/v1:lookup";
pub const MATCHES: &str = "reuse/v1:matches";

/// The identity hash of a goal whose normal form, under its language's normalization, is
/// `normal_form`: the normal form's content hash. Normalization is the language's, so the caller
/// computes the normal form; for a language without one, it is the goal itself.
pub fn identity_hash(normal_form: &Goal) -> Hash {
    normal_form.content_hash()
}

/// A call: the constructions the responder knows for goals with the identity hash `identity`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lookup {
    pub identity: Hash,
}

/// The result of a lookup: content hashes of constructions, each claiming a goal with the
/// identity hash looked up. They still have to be fetched, and checked against one's own goal.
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

    /// A lookup in a fresh envelope with `nonce`.
    pub fn envelope(&self, nonce: Vec<u8>) -> Envelope {
        Envelope::new(nonce, Payload::Call(self.to_call()))
    }

    /// The lookup `call` is, if it is one. An error means a receiver that implements this
    /// extension discards the message.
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

    /// The matches `outcome` is, if it is one. An error means a receiver that implements this
    /// extension discards the message.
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

/// Checks every part of `envelope` that this extension defines. On an error, a receiver that
/// implements it discards the message.
pub fn check(envelope: &Envelope) -> Result<(), Error> {
    match &envelope.payload {
        Payload::Call(call) => Lookup::of(call).map(|_| ()),
        Payload::Response(r) => Matches::of(&r.result).map(|_| ()),
        Payload::Object(_) => Ok(()),
    }
}

/// Why a requester discards a response to a lookup.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discard {
    /// The response is one the core requires the requester to discard.
    Mismatch(Mismatch),
    /// The response's result is not one that this extension defines.
    Invalid(Error),
}

/// The constructions `response` lists, if it answers the lookup `request` with matches, or
/// `None` if it answers with a failure.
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
