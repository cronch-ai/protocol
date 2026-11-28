//! Reference implementation of the Cronch federation protocol (spec/): the encoding profile,
//! content hashes, objects and messages of the core, and the standard extensions.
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
pub mod execution;
pub mod hash;
pub mod header;
pub mod inclusion;
pub mod jobs;
mod lemmas;
pub mod message;
pub mod object;
pub mod reuse;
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
