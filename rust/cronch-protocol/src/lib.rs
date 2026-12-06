//! Reference implementation of the Cronch federation protocol (spec/): the encoding profile,
//! content hashes, objects and messages of the core, and the standard extensions.
//!
//! Each standard extension and transport is a Cargo feature of the same name, such as
//! `inclusion` or `http`. `all` enables every one. Without features, the crate is the core alone.
//!
//! The CBOR layer ([`cbor`]) is formally verified with Verus. Its decoder is total, accepts only
//! canonical encodings, and accepts the encoding of every well-formed value. The typed layer maps
//! the objects and messages of the specification to and from CBOR values. The object and message
//! decoders are verified never to panic, objects to round-trip, envelopes to encode to their
//! canonical value, and decoded envelopes to encode back to the bytes they came from. Distinct
//! well-formed objects are verified to have distinct headers, and so distinct content hashes,
//! unless SHA-256 has a collision. Headers round-trip, the header of an object hashes to the
//! object's content hash, and distinct well-formed headers have distinct content hashes unless
//! SHA-256 has a collision. A requester is verified to discard exactly the responses the core says
//! it discards. The `inclusion` extension's proofs are verified to be accepted exactly when they
//! are valid. See [`object`], [`header`] and [`message`].

#![no_std]
#![cfg_attr(verus_only, verifier::allow(autoderive_clone_without_spec))]
extern crate alloc;

#[cfg(feature = "budget")]
pub mod budget;
pub mod cbor;
#[cfg(feature = "dafny")]
pub mod dafny;
#[cfg(feature = "deadline")]
pub mod deadline;
pub mod error;
#[cfg(feature = "exchange")]
pub mod exchange;
#[cfg(feature = "execution")]
pub mod execution;
pub mod form;
pub mod hash;
pub mod header;
#[cfg(feature = "http")]
pub mod http;
#[cfg(feature = "inclusion")]
pub mod inclusion;
#[cfg(feature = "jobs")]
pub mod jobs;
#[cfg(feature = "lean4")]
pub mod lean4;
mod lemmas;
pub mod message;
#[cfg(any(
    feature = "dafny",
    feature = "lean4",
    feature = "rocq",
    feature = "verus"
))]
mod names;
pub mod object;
#[cfg(feature = "reuse")]
pub mod reuse;
#[cfg(feature = "rocq")]
pub mod rocq;
#[cfg(feature = "serde")]
mod serialization;
#[cfg(feature = "signed")]
pub mod signed;
mod trusted;
#[cfg(feature = "verus")]
pub mod verus;
mod wire;

#[cfg(feature = "budget")]
pub use budget::Budget;
#[cfg(feature = "deadline")]
pub use deadline::Deadline;
pub use error::Error;
pub use hash::Hash;
pub use header::Header;
pub use message::{
    accept, Call, Envelope, Extension, Failure, Mismatch, Outcome, Payload, Reason, Response,
};
#[cfg(any(
    feature = "dafny",
    feature = "lean4",
    feature = "rocq",
    feature = "verus"
))]
pub use names::Composed;
pub use object::{Construction, Definition, Goal, Holes, Object};
#[cfg(feature = "signed")]
pub use signed::{Key, SecretKey, Signatures, Signed};
