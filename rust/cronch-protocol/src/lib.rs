//! The reference implementation of the Cronch federation protocol's core (spec/core.md): its
//! CBOR profile, content hashes, objects and messages.
//!
//! The CBOR layer ([`cbor`]) is verified with Verus: its decoder never panics, accepts only
//! canonical encodings, and gives back every well-formed value from its encoding. The typed
//! layer on top maps the spec's objects and messages to and from it.

#![no_std]
extern crate alloc;

pub mod cbor;
pub mod error;
pub mod hash;
pub mod message;
pub mod object;
mod wire;

pub use error::Error;
pub use hash::Hash;
pub use message::{accept, Call, Envelope, Failure, Mismatch, Outcome, Payload, Reason, Response};
pub use object::{Construction, Definition, Goal, Object};
