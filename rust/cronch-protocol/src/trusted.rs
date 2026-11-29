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
//! - Listing a `BTreeMap` or `BTreeSet` of strings: assumed to give each entry once, with each
//!   string as its UTF-8 bytes. Inserting into one: assumed to replace any entry with an equal
//!   key. `vstd` specifies these only for keys whose `Ord` it models, which `String`'s is not.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use sha2::{Digest, Sha256};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{decode_utf8, encode_utf8, valid_utf8};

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

/// A map with string keys as its entries, each key as its UTF-8 bytes.
pub open spec fn string_map_view(m: Map<String, Vec<u8>>) -> Set<(Seq<u8>, Seq<u8>)> {
    m.kv_pairs().map(|kv: (String, Vec<u8>)| (encode_utf8(kv.0@), kv.1@))
}

/// A set of strings as their UTF-8 bytes.
pub open spec fn string_set_view(s: Set<String>) -> Set<Seq<u8>> {
    s.map(|x: String| encode_utf8(x@))
}

/// TRUSTED: the entries of `m`, each key as its UTF-8 bytes, in some order.
#[verifier::external_body]
pub(crate) fn string_map_entries(m: &BTreeMap<String, Vec<u8>>) -> (r: Vec<(Vec<u8>, Vec<u8>)>)
    ensures
        r@.map_values(|e: (Vec<u8>, Vec<u8>)| (e.0@, e.1@)).to_set() == string_map_view(m@),
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0@ != (#[trigger] r@[j]).0@,
{
    m.iter().map(|(k, v)| (k.as_bytes().to_vec(), v.clone())).collect()
}

/// TRUSTED: the strings of `s` as their UTF-8 bytes, in some order.
#[verifier::external_body]
pub(crate) fn string_set_items(s: &BTreeSet<String>) -> (r: Vec<Vec<u8>>)
    ensures
        r@.map_values(|b: Vec<u8>| b@).to_set() == string_set_view(s@),
        forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i])@ != (#[trigger] r@[j])@,
{
    s.iter().map(|x| x.as_bytes().to_vec()).collect()
}

/// TRUSTED: `m.insert(k, v)`, which replaces any entry whose key is `k`.
#[verifier::external_body]
pub(crate) fn string_map_insert(m: &mut BTreeMap<String, Vec<u8>>, k: String, v: Vec<u8>)
    ensures
        forall|e: (Seq<u8>, Seq<u8>)| #[trigger]
            string_map_view(final(m)@).contains(e) <==> (e == (encode_utf8(k@), v@) || (
            string_map_view(old(m)@).contains(e) && e.0 != encode_utf8(k@))),
{
    m.insert(k, v);
}

/// TRUSTED: `s.insert(k)`.
#[verifier::external_body]
pub(crate) fn string_set_insert(s: &mut BTreeSet<String>, k: String)
    ensures
        string_set_view(final(s)@) == string_set_view(old(s)@).insert(encode_utf8(k@)),
{
    s.insert(k);
}

} // verus!
