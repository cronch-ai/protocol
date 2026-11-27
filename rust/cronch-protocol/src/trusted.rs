//! The trusted boundary of the verified typed layer: the few functions of other crates that
//! verified code calls but Verus cannot see into, each with the smallest specification the proofs
//! need. Nothing here is proved. Everything else the typed layer relies on is either verified or
//! a specification `vstd` itself gives the standard library (`Vec`, `String`, `BTreeMap`,
//! `BTreeSet`).
//!
//! - `sha256`: SHA-256, from the `sha2` crate. Assumed to be a function of its input, nothing
//!   more: the proofs never depend on which digest it returns.
//! - `String::from_utf8`: assumed to accept exactly the bytes that are valid UTF-8 in `vstd`'s
//!   model (`vstd::utf8::valid_utf8`), and to return the string they decode to.

use alloc::string::String;
use alloc::vec::Vec;
use sha2::{Digest, Sha256};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{decode_utf8, valid_utf8};

verus! {

/// SHA-256, as an uninterpreted function.
pub uninterp spec fn spec_sha256(bytes: Seq<u8>) -> [u8; 32];

/// TRUSTED: the SHA-256 digest of `bytes`, by the `sha2` crate.
#[verifier::external_body]
pub(crate) fn sha256(bytes: &[u8]) -> (digest: [u8; 32])
    ensures
        digest == spec_sha256(bytes@),
{
    Sha256::digest(bytes).into()
}

/// TRUSTED: `String::from_utf8`, which accepts exactly the valid UTF-8 and decodes it.
#[verifier::external_body]
pub(crate) fn string_from_utf8(bytes: Vec<u8>) -> (r: Option<String>)
    ensures
        r is Some <==> valid_utf8(bytes@),
        r matches Some(s) ==> s@ == decode_utf8(bytes@),
{
    String::from_utf8(bytes).ok()
}

} // verus!
