//! Reference implementation of the core of the Cronch federation protocol (spec/core.md): the
//! encoding profile, content hashes, objects and messages; and of the standard extensions
//! `budget/v1` (spec/budget-v1.md), `deadline/v1` (spec/deadline-v1.md) and `signed/v1`
//! (spec/signed-v1.md).
//!
//! The CBOR layer ([`cbor`]) is formally verified with Verus. Its decoder is total, accepts only
//! canonical encodings, and accepts the encoding of every well-formed value. The typed layer maps
//! the objects and messages of the specification to and from CBOR values. The object and message
//! decoders are verified never to panic, and objects to round-trip; see [`object`].

#![no_std]
#![cfg_attr(verus_only, verifier::allow(autoderive_clone_without_spec))]
extern crate alloc;

pub mod budget;
pub mod cbor;
pub mod deadline;
pub mod error;
pub mod hash;
pub mod header;
pub mod inclusion;
mod lemmas;
pub mod message;
pub mod object;
#[cfg(feature = "serde")]
mod serialization;
pub mod signed;
mod trusted;
mod wire;

pub use budget::Budget;
pub use deadline::Deadline;
pub use error::Error;
pub use hash::Hash;
pub use header::Header;
pub use message::{
    accept, Call, Envelope, Extension, Failure, Mismatch, Outcome, Payload, Reason, Response,
};
pub use object::{Construction, Definition, Goal, Holes, Object};
pub use signed::{PublicKey, Signed};
