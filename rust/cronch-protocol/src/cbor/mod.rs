//! The protocol's CBOR profile: deterministic CBOR restricted to unsigned integers, byte strings,
//! text strings, arrays, maps with text keys, and links (tag 42 around a `dag-cbor` CID).
//!
//! Everything here is verified with Verus. `decode` and `encode` carry the profile's
//! invariants in their contracts; `theorems` proves them.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::assign_op_pattern,
    clippy::manual_range_contains,
    clippy::question_mark
)]

pub mod decode;
pub mod encode;
pub mod lemmas;
pub mod spec;
pub mod theorems;
pub mod value;

pub use spec::MAX_DEPTH;
pub use value::Value;

use alloc::vec::Vec;
#[cfg(verus_only)]
use spec::*;
#[cfg(verus_only)]
use value::*;
use vstd::prelude::*;

verus! {

/// Decodes one canonical item that fills `input`. Refuses anything else: other major types,
/// tags other than a link, floats and simple values, indefinite lengths, arguments not in their shortest form,
/// invalid UTF-8, non-text, unordered or repeated map keys, nesting deeper than `MAX_DEPTH`,
/// and trailing bytes.
pub fn decode(input: &[u8]) -> (r: Option<Value>)
    ensures
        match r {
            Some(v) => {
                &&& decode_spec(input@) == Some(view_value(v))
                &&& wf(view_value(v), MAX_DEPTH as nat)
                &&& enc(view_value(v)) == input@
            },
            None => {
                &&& decode_spec(input@) is None
                &&& forall|t: SValue| wf(t, MAX_DEPTH as nat) ==> #[trigger] enc(t) != input@
            },
        },
{
    let r = match decode::decode_item(input, 0, MAX_DEPTH) {
        Some((v, q)) => if q == input.len() {
            Some(v)
        } else {
            None
        },
        None => None,
    };
    proof {
        if decode_spec(input@) is Some {
            theorems::theorem_canonical(input@);
        }
        assert forall|t: SValue| wf(t, MAX_DEPTH as nat) && #[trigger] enc(t) == input@ implies decode_spec(
            input@,
        ) == Some(t) by {
            theorems::theorem_round_trip(t);
        }
    }
    r
}

/// Encodes a value. If the value is well formed (as every decoded value is), the bytes are its
/// one canonical encoding, and `decode` gives the value back.
pub fn encode(v: &Value) -> (out: Vec<u8>)
    ensures
        out@ == enc(view_value(*v)),
        wf(view_value(*v), MAX_DEPTH as nat) ==> decode_spec(out@) == Some(view_value(*v)),
{
    let mut out = Vec::new();
    encode::encode_into(v, &mut out);
    assert(out@ =~= enc(view_value(*v)));
    proof {
        if wf(view_value(*v), MAX_DEPTH as nat) {
            theorems::theorem_round_trip(view_value(*v));
        }
    }
    out
}

} // verus!
