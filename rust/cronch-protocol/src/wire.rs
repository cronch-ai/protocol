//! Moving typed messages to and from CBOR values: building maps in canonical key order, and
//! reading a map's fields so that a missing, mistyped or unknown key is an error.
//!
//! The readers are verified: they never panic, and each accepts exactly the values its contract
//! describes.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::assign_op_pattern,
    clippy::manual_range_contains,
    clippy::while_let_loop
)]

use crate::cbor::spec::SValue;
use crate::cbor::{self, Value};
#[cfg(verus_only)]
use crate::cbor::{lemmas::*, spec::*, value::*};
use crate::error::Error;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::hash::{digest_cmp, multihash};
#[cfg(verus_only)]
use crate::lemmas::*;
use crate::trusted::string_from_utf8;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;
#[cfg(verus_only)]
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::{cmp::OrdSpec, iter::IteratorSpec};
#[cfg(verus_only)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_only)]
use vstd::utf8::{
    decode_utf8, decode_utf8_encode_utf8, encode_utf8, encode_utf8_decode_utf8,
    encode_utf8_valid_utf8,
};

/// The order of map keys and of `required`: shorter first, then bytewise.
pub(crate) fn key_order(a: &[u8], b: &[u8]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

#[cfg_attr(
    not(any(
        feature = "budget",
        feature = "deadline",
        feature = "execution",
        feature = "signed"
    )),
    allow(dead_code)
)]
pub(crate) fn map(entries: Vec<(&str, Value)>) -> Value {
    owned_map(
        entries
            .into_iter()
            .map(|(key, value)| (key.as_bytes().to_vec(), value))
            .collect(),
    )
}

#[cfg_attr(
    not(any(
        feature = "budget",
        feature = "deadline",
        feature = "execution",
        feature = "signed"
    )),
    allow(dead_code)
)]
pub(crate) fn owned_map(mut entries: Vec<(Vec<u8>, Value)>) -> Value {
    entries.sort_by(|(a, _), (b, _)| key_order(a, b));
    Value::Map(entries)
}

verus! {

broadcast use {
    crate::hash::lemma_hash_obeys_cmp,
    crate::hash::lemma_hash_view_injective,
    crate::hash::lemma_hash_len,
};

/// The bytes of a string.
pub open spec fn utf8(s: &str) -> Seq<u8> {
    s.spec_bytes()
}

// ---------------------------------------------------------------------------------------
// The values of typed fields

pub open spec fn text_sv(s: Seq<char>) -> SValue {
    SValue::Text(encode_utf8(s))
}

pub open spec fn hash_sv(h: Hash) -> SValue {
    SValue::Bytes(multihash(h@))
}

/// A link to the object whose content hash is `h`: tag 42 around the identity multibase prefix,
/// CID version 1, the `dag-cbor` codec and the multihash.
pub open spec fn link_sv(h: Hash) -> SValue {
    SValue::Link(seq![0x00u8, 0x01u8, 0x71u8] + multihash(h@))
}

pub proof fn lemma_link_sv_wf(h: Hash)
    ensures
        wf(link_sv(h), 0),
{
    let b = seq![0x00u8, 0x01u8, 0x71u8] + multihash(h@);
    assert(b.subrange(0, 5) =~= link_prefix());
}

pub proof fn lemma_link_sv_injective(a: Hash, b: Hash)
    requires
        link_sv(a) == link_sv(b),
    ensures
        a == b,
{
    let x = seq![0x00u8, 0x01u8, 0x71u8] + multihash(a@);
    let y = seq![0x00u8, 0x01u8, 0x71u8] + multihash(b@);
    assert(a@ =~= x.subrange(5, 37));
    assert(b@ =~= y.subrange(5, 37));
}

pub open spec fn hashes_sv(q: Seq<Hash>) -> SValue {
    SValue::Array(q.map_values(|h: Hash| hash_sv(h)))
}

/// A set of hashes: an array of them, ascending.
pub open spec fn hash_set_sv(s: Set<Hash>) -> SValue {
    hashes_sv(listing(s))
}

/// Map entries ordered by their keys, as `key_lt` orders them.
pub open spec fn entry_lt() -> spec_fn((Seq<u8>, SValue), (Seq<u8>, SValue)) -> bool {
    |a: (Seq<u8>, SValue), b: (Seq<u8>, SValue)| crate::cbor::spec::key_lt(a.0, b.0)
}

/// Map keys in order, as `key_lt` orders them.
pub open spec fn key_before() -> spec_fn(Seq<u8>, Seq<u8>) -> bool {
    |a: Seq<u8>, b: Seq<u8>| crate::cbor::spec::key_lt(a, b)
}

pub proof fn lemma_key_before_strict()
    ensures
        strict_order(key_before()),
{
    assert forall|x: Seq<u8>| !#[trigger] key_before()(x, x) by {
        lemma_seq_lt_irreflexive(enc_key(x));
    }
    assert forall|x: Seq<u8>, y: Seq<u8>, z: Seq<u8>| #[trigger]
        key_before()(x, y) && #[trigger] key_before()(y, z) implies key_before()(x, z) by {
        lemma_seq_lt_transitive(enc_key(x), enc_key(y), enc_key(z));
    }
}

pub proof fn lemma_text_sv_injective(a: Seq<char>, b: Seq<char>)
    ensures
        text_sv(a) == text_sv(b) ==> a == b,
{
    encode_utf8_decode_utf8(a);
    encode_utf8_decode_utf8(b);
}

pub proof fn lemma_hash_sv_injective(a: Hash, b: Hash)
    ensures
        hash_sv(a) == hash_sv(b) ==> a == b,
{
    if hash_sv(a) == hash_sv(b) {
        assert(a@ =~= multihash(a@).subrange(2, 34));
        assert(b@ =~= multihash(b@).subrange(2, 34));
    }
}

pub proof fn lemma_hash_set_sv_injective(a: Set<Hash>, b: Set<Hash>)
    ensures
        hash_set_sv(a) == hash_set_sv(b) ==> a == b,
{
    if hash_set_sv(a) == hash_set_sv(b) {
        lemma_listing_exists(a);
        lemma_listing_exists(b);
        let (la, lb) = (listing(a), listing(b));
        assert(la.map_values(|h: Hash| hash_sv(h)).len() == lb.map_values(|h: Hash| hash_sv(h)).len());
        assert forall|i: int| 0 <= i < la.len() implies la[i] == lb[i] by {
            assert(la.map_values(|h: Hash| hash_sv(h))[i] == lb.map_values(|h: Hash| hash_sv(h))[i]);
            lemma_hash_sv_injective(la[i], lb[i]);
        }
        assert(la =~= lb);
    }
}

pub proof fn lemma_hashes_wf(q: Seq<Hash>, d: nat)
    ensures
        wf_items(q.map_values(|h: Hash| hash_sv(h)), d),
    decreases q.len(),
{
    if q.len() > 0 {
        assert(q.map_values(|h: Hash| hash_sv(h)).drop_first() =~= q.drop_first().map_values(
            |h: Hash| hash_sv(h),
        ));
        lemma_hashes_wf(q.drop_first(), d);
        assert(multihash(q[0]@).len() == 34);
        assert(q.map_values(|h: Hash| hash_sv(h))[0] == hash_sv(q[0]));
        assert(wf(q.map_values(|h: Hash| hash_sv(h))[0], d));
        assert(wf_items(q.map_values(|h: Hash| hash_sv(h)).drop_first(), d));
    }
}

pub proof fn lemma_hash_set_wf(s: Set<Hash>, d: nat)
    requires
        d > 0,
        s.len() < limit(),
    ensures
        wf(hash_set_sv(s), d),
{
    lemma_listing_len(s);
    lemma_hashes_wf(listing(s), (d - 1) as nat);
}

pub proof fn lemma_entry_lt_strict()
    ensures
        strict_order(entry_lt()),
{
    assert forall|x: (Seq<u8>, SValue)| !#[trigger] entry_lt()(x, x) by {
        lemma_seq_lt_irreflexive(enc_key(x.0));
    }
    assert forall|x: (Seq<u8>, SValue), y: (Seq<u8>, SValue), z: (Seq<u8>, SValue)| #[trigger]
        entry_lt()(x, y) && #[trigger] entry_lt()(y, z) implies entry_lt()(x, z) by {
        lemma_seq_lt_transitive(enc_key(x.0), enc_key(y.0), enc_key(z.0));
    }
}

/// A well-formed map's entries are sorted.
pub proof fn lemma_wf_entries_sorted(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        wf_entries(es, d),
    ensures
        sorted_by(es, entry_lt()),
    decreases es.len(),
{
    lemma_entry_lt_strict();
    if es.len() > 0 {
        lemma_wf_entries_sorted(es.drop_first(), d);
        let t = es.drop_first();
        assert forall|i: int| 0 <= i < es.len() - 1 implies #[trigger] entry_lt()(es[i], es[i + 1]) by {
            if i > 0 {
                assert(entry_lt()(t[i - 1], t[i]));
            }
        }
        lemma_sorted_by_chain(es, entry_lt());
    }
}

/// A sorted map with each of the entries of a sorted `c`, and no more, is `c`.
pub proof fn lemma_entries_determined(es: Seq<(Seq<u8>, SValue)>, c: Seq<(Seq<u8>, SValue)>)
    requires
        sorted_by(es, entry_lt()),
        sorted_by(c, entry_lt()),
        es.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> es.contains(#[trigger] c[i]),
    ensures
        es == c,
{
    broadcast use Seq::to_set_ensures;

    lemma_entry_lt_strict();
    assert(es.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < es.len() && 0 <= j < es.len() && i != j implies es[i]
            != es[j] by {
            if i < j {
                assert(entry_lt()(es[i], es[j]));
            } else {
                assert(entry_lt()(es[j], es[i]));
            }
        }
    }
    assert(c.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < c.len() && 0 <= j < c.len() && i != j implies c[i]
            != c[j] by {
            if i < j {
                assert(entry_lt()(c[i], c[j]));
            } else {
                assert(entry_lt()(c[j], c[i]));
            }
        }
    }
    es.unique_seq_to_set();
    c.unique_seq_to_set();
    assert(c.to_set().subset_of(es.to_set())) by {
        assert forall|x| c.to_set().contains(x) implies es.to_set().contains(x) by {
            let i = choose|i: int| 0 <= i < c.len() && c[i] == x;
            assert(es.contains(c[i]));
        }
    }
    vstd::set_lib::lemma_subset_equality(c.to_set(), es.to_set());
    lemma_sorted_unique(es, c, entry_lt());
}

/// Keys shorter than 24 bytes are ordered by length, then bytewise.
pub proof fn lemma_short_key_lt(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() < 24,
        b.len() < 24,
    ensures
        crate::cbor::spec::key_lt(a, b) == (a.len() < b.len() || (a.len() == b.len() && seq_lt(a, b))),
{
    reveal_with_fuel(be, 1);
    let ea = enc_key(a);
    let eb = enc_key(b);
    assert(ea =~= seq![(96 + a.len()) as u8] + a);
    assert(eb =~= seq![(96 + b.len()) as u8] + b);
    assert(ea.drop_first() =~= a);
    assert(eb.drop_first() =~= b);
}

// ---------------------------------------------------------------------------------------
// Comparing bytes

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

pub fn str_eq(a: &str, b: &str) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    proof {
        encode_utf8_decode_utf8(a@);
        encode_utf8_decode_utf8(b@);
    }
    bytes_eq(a.as_bytes(), b.as_bytes())
}

/// Whether map key `a` comes strictly before `b`: `key_order`, compared as the keys' encodings.
pub fn key_lt(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == crate::cbor::spec::key_lt(a@, b@),
        a@ != b@ ==> r || crate::cbor::spec::key_lt(b@, a@),
{
    proof {
        assert(a@.len() == a.len() && b@.len() == b.len());
    }
    let mut keys: Vec<u8> = Vec::new();
    cbor::encode::encode_into(&Value::Text(copy(a)), &mut keys);
    let mid = keys.len();
    cbor::encode::encode_into(&Value::Text(copy(b)), &mut keys);
    proof {
        assert(keys@.subrange(0, mid as int) =~= enc_key(a@));
        assert(keys@.subrange(mid as int, keys@.len() as int) =~= enc_key(b@));
        if a@ != b@ {
            lemma_seq_lt_total(enc_key(a@), enc_key(b@));
            if enc_key(a@) == enc_key(b@) {
                lemma_enc_key_injective(a@, b@);
            }
        }
    }
    cbor::decode::slice_lt(keys.as_slice(), 0, mid, mid, keys.len())
}

/// Distinct keys have distinct encodings.
pub proof fn lemma_enc_key_injective(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() < limit(),
        b.len() < limit(),
        enc_key(a) == enc_key(b),
    ensures
        a == b,
{
    let s = enc_key(a);
    lemma_head_len(3, a.len());
    lemma_head_len(3, b.len());
    assert(s.subrange(0, head(3, a.len()).len() as int) =~= head(3, a.len()));
    assert(enc_key(b).subrange(0, head(3, b.len()).len() as int) =~= head(3, b.len()));
    lemma_read_head_complete(s, 0, 3, a.len());
    lemma_read_head_complete(s, 0, 3, b.len());
    assert(a =~= s.subrange(head(3, a.len()).len() as int, s.len() as int));
    assert(b =~= s.subrange(head(3, b.len()).len() as int, s.len() as int));
}

/// A copy of `value`. `Value` does not derive `Clone`.
#[verifier::loop_isolation(false)]
pub fn clone_value(value: &Value) -> (r: Value)
    ensures
        view_value(r) == view_value(*value),
    decreases value,
{
    match value {
        Value::Uint(n) => Value::Uint(*n),
        Value::Bytes(b) => Value::Bytes(copy(b.as_slice())),
        Value::Text(t) => Value::Text(copy(t.as_slice())),
        Value::Link(b) => Value::Link(copy(b.as_slice())),
        Value::Array(items) => {
            let mut out: Vec<Value> = Vec::new();
            let mut i: usize = 0;
            while i < items.len()
                invariant
                    i <= items.len(),
                    out@.len() == i,
                    forall|j: int|
                        0 <= j < i ==> view_value(#[trigger] out@[j]) == view_value(items@[j]),
                decreases items.len() - i,
            {
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*items, i as int);
                    assert(*items == value->Array_0);
                    assert(decreases_to!(*value => *items));
                    assert(decreases_to!(*value => items[i as int]));
                }
                out.push(clone_value(&items[i]));
                i = i + 1;
            }
            proof {
                lemma_view_items_index(out@);
                lemma_view_items_index(items@);
                assert(view_items(out@) =~= view_items(items@));
            }
            Value::Array(out)
        },
        Value::Map(entries) => {
            let mut out: Vec<(Vec<u8>, Value)> = Vec::new();
            let mut i: usize = 0;
            while i < entries.len()
                invariant
                    i <= entries.len(),
                    out@.len() == i,
                    forall|j: int|
                        0 <= j < i ==> (#[trigger] out@[j]).0@ == entries@[j].0@ && view_value(
                            out@[j].1,
                        ) == view_value(entries@[j].1),
                decreases entries.len() - i,
            {
                let (k, v) = &entries[i];
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*entries, i as int);
                    assert(*entries == value->Map_0);
                    assert(decreases_to!(*value => *entries));
                    assert(decreases_to!(*entries => entries[i as int]));
                    assert(decreases_to!(entries[i as int] => entries[i as int].1));
                    assert(decreases_to!(*value => entries[i as int].1));
                }
                out.push((copy(k.as_slice()), clone_value(v)));
                i = i + 1;
            }
            proof {
                lemma_view_entries_index(out@);
                lemma_view_entries_index(entries@);
                assert(view_entries(out@) =~= view_entries(entries@));
            }
            Value::Map(out)
        },
    }
}

// ---------------------------------------------------------------------------------------
// Writing fields

pub fn text(s: &str) -> (v: Value)
    ensures
        view_value(v) == text_sv(s@),
{
    Value::Text(copy(s.as_bytes()))
}

pub fn bytes(b: &[u8]) -> (v: Value)
    ensures
        view_value(v) == SValue::Bytes(b@),
{
    Value::Bytes(copy(b))
}

pub fn copy(b: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == b@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b.len(),
            out@ == b@.subrange(0, i as int),
        decreases b.len() - i,
    {
        out.push(b[i]);
        i = i + 1;
        assert(out@ =~= b@.subrange(0, i as int));
    }
    assert(out@ =~= b@);
    out
}

/// A copy of a map's entries.
pub fn copy_entries(entries: &[(Vec<u8>, Value)]) -> (r: Vec<(Vec<u8>, Value)>)
    ensures
        view_entries(r@) == view_entries(entries@),
{
    let mut out: Vec<(Vec<u8>, Value)> = Vec::new();
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            i <= entries.len(),
            out@.len() == i,
            forall|j: int|
                0 <= j < i ==> (#[trigger] out@[j]).0@ == entries@[j].0@ && view_value(out@[j].1)
                    == view_value(entries@[j].1),
        decreases entries.len() - i,
    {
        let (k, v) = &entries[i];
        out.push((copy(k.as_slice()), clone_value(v)));
        i = i + 1;
    }
    proof {
        lemma_view_entries_index(out@);
        lemma_view_entries_index(entries@);
        assert(view_entries(out@) =~= view_entries(entries@));
    }
    out
}

/// Entries with distinct keys, in key order.
pub fn sort_entries(entries: Vec<(Vec<u8>, Value)>) -> (r: Vec<(Vec<u8>, Value)>)
    requires
        forall|i: int, j: int|
            0 <= i < j < entries@.len() ==> (#[trigger] entries@[i]).0@
                != (#[trigger] entries@[j]).0@,
    ensures
        view_entries(r@).to_set() == view_entries(entries@).to_set(),
        sorted_by(view_entries(r@), entry_lt()),
{
    broadcast use Seq::to_set_ensures;

    let ghost orig = view_entries(entries@);
    proof {
        lemma_view_entries_index(entries@);
        lemma_entry_lt_strict();
    }
    let mut rest = entries;
    let mut out: Vec<(Vec<u8>, Value)> = Vec::new();
    proof {
        assert(orig.take(rest@.len() as int) =~= orig);
        assert(view_entries(out@) =~= Seq::<(Seq<u8>, SValue)>::empty());
        assert(orig.skip(rest@.len() as int).to_set() =~= Set::<(Seq<u8>, SValue)>::empty());
        assert(Seq::<(Seq<u8>, SValue)>::empty().to_set() =~= Set::<(Seq<u8>, SValue)>::empty());
    }
    loop
        invariant
            orig.len() == entries@.len(),
            forall|j: int|
                0 <= j < orig.len() ==> #[trigger] orig[j] == (
                    entries@[j].0@,
                    view_value(entries@[j].1),
                ),
            forall|i: int, j: int|
                0 <= i < j < orig.len() ==> (#[trigger] orig[i]).0 != (#[trigger] orig[j]).0,
            rest@.len() <= orig.len(),
            forall|j: int| 0 <= j < rest@.len() ==> #[trigger] rest@[j] == entries@[j],
            view_entries(out@).to_set() == orig.skip(rest@.len() as int).to_set(),
            sorted_by(view_entries(out@), entry_lt()),
            strict_order(entry_lt()),
        ensures
            rest@.len() == 0,
        decreases rest@.len(),
    {
        let ghost n = rest@.len() as int;
        let x = match rest.pop() {
            Some(x) => x,
            None => break,
        };
        let ghost xv = (x.0@, view_value(x.1));
        let ghost ov = view_entries(out@);
        proof {
            assert(x == entries@[n - 1]);
            assert(xv == orig[n - 1]);
            lemma_view_entries_index(out@);
            assert forall|j: int| 0 <= j < ov.len() implies (#[trigger] ov[j]).0 != xv.0 by {
                assert(ov.to_set().contains(ov[j]));
                assert(orig.skip(n).contains(ov[j]));
                let m = choose|m: int| 0 <= m < orig.skip(n).len() && orig.skip(n)[m] == ov[j];
                assert(orig[n + m] == ov[j]);
            }
        }
        let mut i: usize = 0;
        loop
            invariant
                i <= out@.len(),
                ov == view_entries(out@),
                ov.len() == out@.len(),
                forall|j: int|
                    0 <= j < out@.len() ==> #[trigger] ov[j] == (
                        out@[j].0@,
                        view_value(out@[j].1),
                    ),
                forall|j: int| 0 <= j < i ==> entry_lt()(#[trigger] ov[j], xv),
                xv == (x.0@, view_value(x.1)),
                forall|j: int| 0 <= j < ov.len() ==> (#[trigger] ov[j]).0 != xv.0,
            ensures
                i <= out@.len(),
                forall|j: int| 0 <= j < i ==> entry_lt()(#[trigger] ov[j], xv),
                i < out@.len() ==> entry_lt()(xv, ov[i as int]),
            decreases out@.len() - i,
        {
            if i == out.len() {
                break;
            }
            let before = key_lt(out[i].0.as_slice(), x.0.as_slice());
            proof {
                assert(ov[i as int] == (out@[i as int].0@, view_value(out@[i as int].1)));
                assert(before == crate::cbor::spec::key_lt(ov[i as int].0, xv.0));
            }
            if !before {
                proof {
                    assert(ov[i as int].0 != xv.0);
                }
                break;
            }
            i = i + 1;
        }
        out.insert(i, x);
        proof {
            let nv = ov.insert(i as int, xv);
            lemma_view_entries_index(out@);
            assert(view_entries(out@) =~= nv);
            assert forall|a: int, b: int| 0 <= a < b < nv.len() implies #[trigger] entry_lt()(
                nv[a],
                nv[b],
            ) by {
                if b == i {
                    assert(nv[a] == ov[a]);
                } else if a == i {
                    assert(nv[b] == ov[b - 1]);
                    if b - 1 > i {
                        assert(entry_lt()(ov[i as int], ov[b - 1]));
                    }
                } else {
                    let a0 = if a < i { a } else { a - 1 };
                    let b0 = if b < i { b } else { b - 1 };
                    assert(nv[a] == ov[a0] && nv[b] == ov[b0]);
                    assert(entry_lt()(ov[a0], ov[b0]));
                }
            }
            assert(nv.to_set() =~= ov.to_set().insert(xv)) by {
                assert forall|y| nv.contains(y) implies ov.to_set().insert(xv).contains(y) by {
                    let k = choose|k: int| 0 <= k < nv.len() && nv[k] == y;
                    if k < i {
                        assert(ov[k] == y);
                    } else if k > i {
                        assert(ov[k - 1] == y);
                    }
                }
                assert forall|y| ov.to_set().insert(xv).contains(y) implies nv.contains(y) by {
                    if y == xv {
                        assert(nv[i as int] == y);
                    } else {
                        let k = choose|k: int| 0 <= k < ov.len() && ov[k] == y;
                        if k < i {
                            assert(nv[k] == y);
                        } else {
                            assert(nv[k + 1] == y);
                        }
                    }
                }
            }
            let s1 = orig.skip(n - 1);
            let s0 = orig.skip(n);
            assert(s1.to_set() =~= s0.to_set().insert(xv)) by {
                assert forall|y| s1.contains(y) implies s0.to_set().insert(xv).contains(y) by {
                    let k = choose|k: int| 0 <= k < s1.len() && s1[k] == y;
                    if k > 0 {
                        assert(s0[k - 1] == y);
                    }
                }
                assert forall|y| s0.to_set().insert(xv).contains(y) implies s1.contains(y) by {
                    if y == xv {
                        assert(s1[0] == y);
                    } else {
                        let k = choose|k: int| 0 <= k < s0.len() && s0[k] == y;
                        assert(s1[k + 1] == y);
                    }
                }
            }
        }
    }
    proof {
        assert(orig.skip(0) =~= orig);
    }
    out
}

pub fn hash(h: &Hash) -> (v: Value)
    ensures
        view_value(v) == hash_sv(*h),
{
    let m = h.to_multihash();
    Value::Bytes(copy(m.as_slice()))
}

pub fn link(h: &Hash) -> (v: Value)
    ensures
        view_value(v) == link_sv(*h),
{
    let m = h.to_multihash();
    let mut b: Vec<u8> = Vec::new();
    b.push(0x00);
    b.push(0x01);
    b.push(0x71);
    let mut i: usize = 0;
    while i < m.len()
        invariant
            i <= m@.len(),
            m@.len() == 34,
            b@ == seq![0x00u8, 0x01u8, 0x71u8] + m@.subrange(0, i as int),
        decreases m.len() - i,
    {
        b.push(m[i]);
        i = i + 1;
        assert(b@ =~= seq![0x00u8, 0x01u8, 0x71u8] + m@.subrange(0, i as int));
    }
    assert(m@.subrange(0, 34) =~= m@);
    Value::Link(b)
}

/// The content hash that a link names.
pub fn to_link(value: &Value) -> (r: Result<Hash, Error>)
    ensures
        r matches Ok(h) ==> view_value(*value) == link_sv(h),
        forall|h: Hash| view_value(*value) == #[trigger] link_sv(h) ==> r == Ok::<Hash, Error>(h),
{
    match value {
        Value::Link(b) => {
            if b.len() != 37 || b[0] != 0x00 || b[1] != 0x01 || b[2] != 0x71 {
                proof {
                    assert forall|h: Hash| view_value(*value) == #[trigger] link_sv(h) implies false by {
                        let x = seq![0x00u8, 0x01u8, 0x71u8] + multihash(h@);
                        assert(x.len() == 37);
                        assert(x[0] == 0x00u8 && x[1] == 0x01u8 && x[2] == 0x71u8);
                    }
                }
                return Err(Error::Invalid("not a link to a dag-cbor object"));
            }
            let mut m: Vec<u8> = Vec::new();
            let mut i: usize = 3;
            while i < 37
                invariant
                    3 <= i <= 37,
                    b@.len() == 37,
                    m@ == b@.subrange(3, i as int),
                decreases 37 - i,
            {
                m.push(b[i]);
                i = i + 1;
                assert(m@ =~= b@.subrange(3, i as int));
            }
            match Hash::from_multihash(m.as_slice()) {
                Some(h) => {
                    proof {
                        assert(b@ =~= seq![0x00u8, 0x01u8, 0x71u8] + m@);
                        assert forall|g: Hash| view_value(*value) == #[trigger] link_sv(g) implies h == g by {
                            lemma_link_sv_injective(h, g);
                        }
                    }
                    Ok(h)
                },
                None => {
                    proof {
                        assert forall|h: Hash| view_value(*value) == #[trigger] link_sv(h) implies false by {
                            let x = seq![0x00u8, 0x01u8, 0x71u8] + multihash(h@);
                            assert(m@ =~= x.subrange(3, 37));
                            assert(x.subrange(3, 37) =~= multihash(h@));
                        }
                    }
                    Err(Error::Invalid("not a SHA2-256 multihash"))
                },
            }
        },
        _ => Err(Error::Invalid("expected a link")),
    }
}

#[cfg_attr(not(feature = "reuse"), allow(dead_code))]
pub fn hash_set(set: &BTreeSet<Hash>) -> (v: Value)
    ensures
        view_value(v) == hash_set_sv(set@),
        v matches Value::Array(items) && items@.len() == set@.len(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;

    let mut items: Vec<Value> = Vec::new();
    let mut it = set.iter();
    let ghost all = IteratorSpec::remaining(&it).unref();
    let ghost mut done: Seq<Hash> = Seq::empty();
    proof {
        lemma_hash_lt_strict();
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        let rem = IteratorSpec::remaining(&it);
        assert(vstd::std_specs::btree::key_obeys_cmp_spec::<Hash>());
        assert(obeys_cmp::<&Hash>());
        assert(vstd::std_specs::btree::increasing_seq(rem));
        vstd::std_specs::btree::axiom_increasing_seq_meaning::<&Hash>(rem);
        assert forall|a: int, b: int| 0 <= a < b < all.len() implies #[trigger] hash_lt()(
            all[a],
            all[b],
        ) by {
            assert(all.len() == rem.len());
            assert(OrdSpec::cmp_spec(&rem[a], &rem[b]) is Less);
            assert(all[a] == *rem[a]);
            assert(all[b] == *rem[b]);
        }
    }
    loop
        invariant
            IteratorSpec::decrease(&it) is Some,
            IteratorSpec::obeys_prophetic_iter_laws(&it),
            all == done + IteratorSpec::remaining(&it).unref(),
            all.to_set() == set@,
            all.len() == set@.len(),
            sorted_by(all, hash_lt()),
            items@.len() == done.len(),
            forall|j: int| 0 <= j < done.len() ==> view_value(#[trigger] items@[j]) == hash_sv(done[j]),
        ensures
            done == all,
        decreases IteratorSpec::decrease(&it)->0,
    {
        let ghost before = IteratorSpec::remaining(&it).unref();
        match it.next() {
            Some(h) => {
                proof {
                    assert(before[0] == *h);
                    assert(IteratorSpec::remaining(&it).unref() =~= before.drop_first());
                    done = done.push(*h);
                    assert(all =~= done + IteratorSpec::remaining(&it).unref());
                }
                items.push(hash(h));
            },
            None => {
                assert(done =~= all);
                break;
            },
        }
    }
    proof {
        lemma_listing(set@, all);
        lemma_view_items_index(items@);
        assert(view_items(items@) =~= all.map_values(|h: Hash| hash_sv(h)));
    }
    Value::Array(items)
}

// ---------------------------------------------------------------------------------------
// Reading fields

/// A map's fields, taken one at a time. `finish` refuses any left over.
// Only proofs read the ghost fields.
#[allow(dead_code)]
pub struct Fields {
    pub entries: Vec<(Vec<u8>, Value)>,
    pub orig: Ghost<Seq<(Seq<u8>, SValue)>>,
    pub taken: Ghost<nat>,
}

/// Whether `es[i]` is the first entry with key `k`.
pub open spec fn first(es: Seq<(Seq<u8>, SValue)>, k: Seq<u8>, i: int) -> bool {
    0 <= i < es.len() && es[i].0 == k && forall|j: int| 0 <= j < i ==> es[j].0 != k
}

impl Fields {
    pub open spec fn view(&self) -> Seq<(Seq<u8>, SValue)> {
        view_entries(self.entries@)
    }

    /// Every entry left is one of the map's, and every one is left or taken.
    pub open spec fn inv(&self) -> bool {
        &&& self.view().len() + self.taken@ == self.orig@.len()
        &&& forall|i: int| 0 <= i < self.view().len() ==> self.orig@.contains(#[trigger] self.view()[i])
    }

    /// The fields of a map whose `"type"` is `kind`.
    pub fn of(value: Value, kind: &str) -> (r: Result<Fields, Error>)
        ensures
            r matches Ok(f) ==> {
                &&& f.inv()
                &&& view_value(value) == SValue::Map(f.orig@)
                &&& f.taken@ == 1
                &&& f.orig@.contains((utf8("type"), text_sv(kind@)))
            },
            forall|es: Seq<(Seq<u8>, SValue)>, t: int|
                view_value(value) == SValue::Map(es) && #[trigger] first(es, utf8("type"), t)
                    && es[t].1 == text_sv(kind@) ==> (r matches Ok(f) && f@ == es.remove(t)),
    {
        let (actual, fields) = Fields::any(value)?;
        if !str_eq(actual.as_str(), kind) {
            return Err(Error::Invalid("not the kind of map expected here"));
        }
        Ok(fields)
    }

    /// The `"type"` and other fields of any map, for the caller to dispatch on.
    pub fn any(value: Value) -> (r: Result<(String, Fields), Error>)
        ensures
            r matches Ok((kind, f)) ==> {
                &&& f.inv()
                &&& view_value(value) == SValue::Map(f.orig@)
                &&& f.taken@ == 1
                &&& f.orig@.contains((utf8("type"), text_sv(kind@)))
            },
            forall|es: Seq<(Seq<u8>, SValue)>, t: int, c: Seq<char>|
                view_value(value) == SValue::Map(es) && #[trigger] first(es, utf8("type"), t)
                    && es[t].1 == #[trigger] text_sv(c) ==> (r matches Ok((kind, f)) && kind@ == c
                    && f@ == es.remove(t)),
    {
        match value {
            Value::Map(entries) => {
                let mut fields = Fields {
                    entries,
                    orig: Ghost(view_entries(entries@)),
                    taken: Ghost(0),
                };
                proof {
                    assert forall|i: int| 0 <= i < fields.view().len() implies fields.orig@.contains(
                        #[trigger] fields.view()[i],
                    ) by {}
                }
                let kind = to_text(fields.required("type")?)?;
                Ok((kind, fields))
            },
            _ => Err(Error::Invalid("expected a map")),
        }
    }

    /// The fields of a map with no `"type"`, such as an extension's data.
    // Kept in every build, not cfg'd out, so that Verus verifies it without the extensions.
    #[cfg_attr(
        not(any(feature = "budget", feature = "deadline", feature = "signed")),
        allow(dead_code)
    )]
    pub fn untyped(entries: Vec<(Vec<u8>, Value)>) -> (f: Fields)
        ensures
            f.inv(),
            f.orig@ == view_entries(entries@),
            f@ == view_entries(entries@),
            f.taken@ == 0,
    {
        let fields = Fields {
            entries,
            orig: Ghost(view_entries(entries@)),
            taken: Ghost(0),
        };
        proof {
            assert forall|i: int| 0 <= i < fields.view().len() implies fields.orig@.contains(
                #[trigger] fields.view()[i],
            ) by {}
        }
        fields
    }

    pub fn optional(&mut self, key: &str) -> (r: Option<Value>)
        ensures
            old(self).inv() ==> final(self).inv(),
            final(self).orig == old(self).orig,
            match r {
                Some(v) => {
                    &&& final(self).taken@ == old(self).taken@ + 1
                    &&& (old(self).inv() ==> old(self).orig@.contains((utf8(key), view_value(v))))
                },
                None => {
                    &&& final(self)@ == old(self)@
                    &&& final(self).taken == old(self).taken
                    &&& forall|j: int| 0 <= j < old(self)@.len() ==> old(self)@[j].0 != utf8(key)
                },
            },
            forall|i: int| #[trigger]
                first(old(self)@, utf8(key), i) ==> (r matches Some(v) && view_value(v)
                    == old(self)@[i].1 && final(self)@ == old(self)@.remove(i)),
    {
        let ghost before = self@;
        proof {
            lemma_view_entries_index(self.entries@);
        }
        let k = key.as_bytes();
        assert(k@ == utf8(key));
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                i <= self.entries.len(),
                k@ == utf8(key),
                self@ == before,
                self.orig == old(self).orig,
                self.taken == old(self).taken,
                *self == *old(self),
                forall|j: int| 0 <= j < i ==> before[j].0 != utf8(key),
                before.len() == self.entries@.len(),
                forall|j: int|
                    0 <= j < self.entries@.len() ==> #[trigger] before[j] == (
                        self.entries@[j].0@,
                        view_value(self.entries@[j].1),
                    ),
            decreases self.entries.len() - i,
        {
            assert(before[i as int] == (self.entries@[i as int].0@, view_value(self.entries@[i as int].1)));
            if bytes_eq(self.entries[i].0.as_slice(), k) {
                let ghost e = before[i as int];
                let ghost es = self.entries@;
                let (_, v) = self.entries.remove(i);
                proof {
                    assert(e == (utf8(key), view_value(v)));
                    assert forall|j: int| #[trigger] first(before, utf8(key), j) implies j == i by {}
                    lemma_view_entries_index(self.entries@);
                    assert(self.entries@ =~= es.remove(i as int));
                    assert(self@ =~= before.remove(i as int));
                    self.taken = Ghost((self.taken@ + 1) as nat);
                    if old(self).inv() {
                        assert(self.orig@.contains(e));
                        assert forall|j: int| 0 <= j < self@.len() implies self.orig@.contains(
                            #[trigger] self@[j],
                        ) by {
                            if j < i {
                                assert(self@[j] == before[j]);
                            } else {
                                assert(self@[j] == before[j + 1]);
                            }
                        }
                    }
                }
                return Some(v);
            }
            i = i + 1;
        }
        None
    }

    pub fn required(&mut self, key: &'static str) -> (r: Result<Value, Error>)
        ensures
            old(self).inv() ==> final(self).inv(),
            final(self).orig == old(self).orig,
            r matches Ok(v) ==> {
                &&& final(self).taken@ == old(self).taken@ + 1
                &&& (old(self).inv() ==> old(self).orig@.contains((utf8(key), view_value(v))))
            },
            forall|i: int| #[trigger]
                first(old(self)@, utf8(key), i) ==> (r matches Ok(v) && view_value(v)
                    == old(self)@[i].1 && final(self)@ == old(self)@.remove(i)),
    {
        match self.optional(key) {
            Some(v) => Ok(v),
            None => Err(Error::Missing(key)),
        }
    }

    /// The fields not yet taken.
    pub fn into_entries(self) -> (r: Vec<(Vec<u8>, Value)>)
        ensures
            view_entries(r@) == self@,
    {
        self.entries
    }

    pub fn finish(self) -> (r: Result<(), Error>)
        ensures
            r is Ok <==> self@.len() == 0,
    {
        if self.entries.is_empty() {
            Ok(())
        } else {
            Err(Error::Invalid("a key this kind of map doesn't have"))
        }
    }
}

pub fn to_bytes(value: Value) -> (r: Result<Vec<u8>, Error>)
    ensures
        r matches Ok(b) ==> view_value(value) == SValue::Bytes(b@),
        view_value(value) is Bytes ==> r is Ok,
{
    match value {
        Value::Bytes(b) => Ok(b),
        _ => Err(Error::Invalid("expected a byte string")),
    }
}

pub fn to_text(value: Value) -> (r: Result<String, Error>)
    ensures
        r matches Ok(s) ==> view_value(value) == text_sv(s@),
        forall|c: Seq<char>| view_value(value) == #[trigger] text_sv(c) ==> (r matches Ok(s) && s@
            == c),
{
    match value {
        Value::Text(t) => {
            proof {
                assert forall|c: Seq<char>| view_value(value) == #[trigger] text_sv(c) implies vstd::utf8::valid_utf8(
                    t@,
                ) && decode_utf8(t@) == c by {
                    encode_utf8_valid_utf8(c);
                    encode_utf8_decode_utf8(c);
                }
            }
            match string_from_utf8(t) {
                Some(s) => {
                    proof {
                        decode_utf8_encode_utf8(t@);
                    }
                    Ok(s)
                },
                None => Err(Error::Invalid("text isn't UTF-8")),
            }
        },
        _ => Err(Error::Invalid("expected a text string")),
    }
}

pub fn to_array(value: Value) -> (r: Result<Vec<Value>, Error>)
    ensures
        r matches Ok(items) ==> view_value(value) == SValue::Array(view_items(items@)),
        view_value(value) is Array ==> r is Ok,
{
    match value {
        Value::Array(items) => Ok(items),
        _ => Err(Error::Invalid("expected an array")),
    }
}

pub fn to_hash(value: &Value) -> (r: Result<Hash, Error>)
    ensures
        r matches Ok(h) ==> view_value(*value) == hash_sv(h),
        forall|h: Hash| view_value(*value) == #[trigger] hash_sv(h) ==> r == Ok::<Hash, Error>(h),
{
    match value {
        Value::Bytes(b) => match Hash::from_multihash(b.as_slice()) {
            Some(h) => {
                proof {
                    assert forall|g: Hash| view_value(*value) == #[trigger] hash_sv(g) implies h == g by {
                        lemma_hash_sv_injective(h, g);
                    }
                }
                Ok(h)
            },
            None => Err(Error::Invalid("not a SHA2-256 multihash")),
        },
        _ => Err(Error::Invalid("expected a byte string")),
    }
}

/// A list of hashes that must be a set: strictly ascending, so with no repeats.
#[cfg_attr(not(feature = "reuse"), allow(dead_code))]
pub fn to_hash_set(value: Value) -> (r: Result<BTreeSet<Hash>, Error>)
    ensures
        r matches Ok(s) ==> view_value(value) == hash_set_sv(s@),
        forall|s: Set<Hash>| view_value(value) == #[trigger] hash_set_sv(s) ==> (r matches Ok(x)
            && x@ == s),
{
    let ghost v = view_value(value);
    let items = to_array(value)?;
    let mut set = BTreeSet::new();
    let mut last: Option<Hash> = None;
    let mut i: usize = 0;
    let ghost mut hs: Seq<Hash> = Seq::empty();
    proof {
        lemma_hash_lt_strict();
        lemma_view_items_index(items@);
    }
    while i < items.len()
        invariant
            i <= items.len(),
            v == view_value(value),
            v == SValue::Array(view_items(items@)),
            view_items(items@).len() == items@.len(),
            forall|j: int| 0 <= j < items@.len() ==> #[trigger] view_items(items@)[j] == view_value(items@[j]),
            hs.len() == i,
            set@ == hs.to_set(),
            sorted_by(hs, hash_lt()),
            i > 0 ==> last == Some(hs[i - 1]),
            i == 0 ==> last is None,
            forall|j: int| 0 <= j < i ==> view_value(#[trigger] items@[j]) == hash_sv(hs[j]),
            forall|s: Set<Hash>| v == #[trigger] hash_set_sv(s) ==> hs == listing(s).take(i as int),
        decreases items.len() - i,
    {
        proof {
            assert forall|s: Set<Hash>| v == #[trigger] hash_set_sv(s) implies view_value(items@[i as int])
                == hash_sv(listing(s)[i as int]) by {
                assert(listing(s).map_values(|h: Hash| hash_sv(h))[i as int] == view_items(items@)[i as int]);
            }
        }
        let h = match to_hash(&items[i]) {
            Ok(h) => h,
            Err(e) => {
                proof {
                    assert forall|s: Set<Hash>| v != #[trigger] hash_set_sv(s) by {
                        if v == hash_set_sv(s) {
                            assert(view_value(items@[i as int]) == hash_sv(listing(s)[i as int]));
                        }
                    }
                }
                return Err(e);
            },
        };
        if let Some(prev) = last {
            proof {
                assert(prev == hs[i - 1]);
            }
            match prev.cmp(&h) {
                Ordering::Less => {},
                _ => {
                    proof {
                        assert forall|s: Set<Hash>| v != #[trigger] hash_set_sv(s) by {
                            if v == hash_set_sv(s) {
                                lemma_listing_exists(s);
                                let l = listing(s);
                                assert(hs[i - 1] == l.take(i as int)[i - 1]);
                                lemma_hash_sv_injective(h, l[i as int]);
                                assert(hash_lt()(l[i - 1], l[i as int]));
                            }
                        }
                    }
                    return Err(Error::Invalid("hashes not in strictly ascending order"));
                },
            }
        }
        let ghost old_hs = hs;
        proof {
            lemma_hash_lt_strict();
            let hs2 = hs.push(h);
            if i > 0 {
                assert(hash_lt()(hs[i - 1], h));
            }
            assert forall|a: int, b: int| 0 <= a < b < hs2.len() implies #[trigger] hash_lt()(
                hs2[a],
                hs2[b],
            ) by {
                if b < i {
                    assert(hash_lt()(hs[a], hs[b]));
                } else if a < i - 1 {
                    assert(hash_lt()(hs[a], hs[i - 1]));
                }
            }
            assert forall|s: Set<Hash>| v == #[trigger] hash_set_sv(s) implies hs2 == listing(s).take(
                i + 1,
            ) by {
                assert(hs == listing(s).take(i as int));
                lemma_hash_sv_injective(h, listing(s)[i as int]);
                assert(h == listing(s)[i as int]);
                assert(hs2 =~= listing(s).take(i + 1));
            }
            hs = hs2;
            assert(hs.drop_last() =~= old_hs);
        }
        let ghost prior = set@;
        set.insert(h);
        last = Some(h);
        proof {
            broadcast use vstd::std_specs::btree::group_btree_axioms;

            assert(set@ == prior.insert(h));
            hs.drop_last().lemma_push_to_set_commute(h);
            assert(hs.drop_last().push(h) == hs);
        }
        i = i + 1;
    }
    proof {
        lemma_listing(set@, hs);
        assert(view_items(items@) =~= hs.map_values(|h: Hash| hash_sv(h)));
        assert forall|s: Set<Hash>| v == #[trigger] hash_set_sv(s) implies set@ == s by {
            lemma_hash_set_sv_injective(set@, s);
        }
    }
    Ok(set)
}

/// The items of an array, last first, for taking in order with `pop`.
pub fn reversed<T>(mut items: Vec<T>) -> (r: Vec<T>)
    ensures
        r@ == items@.reverse(),
{
    let ghost all = items@;
    let mut out: Vec<T> = Vec::new();
    loop
        invariant
            all == items@ + out@.reverse(),
        ensures
            items@.len() == 0,
        decreases items.len(),
    {
        match items.pop() {
            Some(x) => out.push(x),
            None => break,
        }
        assert(all =~= items@ + out@.reverse());
    }
    assert(out@.reverse() =~= all);
    assert(out@ =~= all.reverse());
    out
}

/// A lowercase letter or a digit.
pub open spec fn name_char(c: u8) -> bool {
    (b'a' <= c && c <= b'z') || (b'0' <= c && c <= b'9')
}

/// `[a-z0-9]+(<separator>[a-z0-9]+)*`: lowercase letters and digits, in runs joined by single
/// separators.
pub open spec fn spec_name(s: Seq<u8>, separator: u8) -> bool {
    &&& s.len() > 0
    &&& name_char(s[0])
    &&& forall|i: int|
        0 <= i < s.len() ==> name_char(#[trigger] s[i]) || (s[i] == separator && i + 1 < s.len()
            && name_char(s[i + 1]))
}

/// `[1-9][0-9]*`: a positive decimal number without leading zeros.
pub open spec fn spec_version(s: Seq<u8>) -> bool {
    &&& s.len() > 0
    &&& b'1' <= s[0] <= b'9'
    &&& forall|i: int| 0 <= i < s.len() ==> b'0' <= #[trigger] s[i] <= b'9'
}

/// `s` is a namespace whose name ends at `i`, before `/v` and its version.
pub open spec fn namespace_at(s: Seq<u8>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 2 <= s.len()
    &&& s[i] == b'/'
    &&& s[i + 1] == b'v'
    &&& spec_name(s.take(i), b'-')
    &&& spec_version(s.skip(i + 2))
}

/// The `namespace` of `core.cddl`: `[a-z0-9]+(-[a-z0-9]+)*/v[1-9][0-9]*`.
pub open spec fn spec_namespace(s: Seq<u8>) -> bool {
    exists|i: int| #[trigger] namespace_at(s, i)
}

/// `s` is an extension name whose namespace ends at the colon at `i`.
pub open spec fn extension_name_at(s: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < s.len()
    &&& s[i] == b':'
    &&& spec_namespace(s.take(i))
    &&& spec_name(s.skip(i + 1), b'_')
}

/// The `extension-name` of `core.cddl`: a namespace, a colon, and `[a-z0-9]+(_[a-z0-9]+)*`.
pub open spec fn spec_extension_name(s: Seq<u8>) -> bool {
    exists|i: int| #[trigger] extension_name_at(s, i)
}

/// The `requirement` of `core.cddl`: a namespace or an extension name.
pub open spec fn spec_requirement(s: Seq<u8>) -> bool {
    spec_namespace(s) || spec_extension_name(s)
}

/// A namespace has one `/v`, the last: its version is digits.
proof fn lemma_namespace_at_unique(s: Seq<u8>, i: int, j: int)
    requires
        namespace_at(s, j),
        0 <= i,
        i + 2 <= s.len(),
        s[i] == b'/',
        s[i + 1] == b'v',
    ensures
        i <= j,
{
    if i > j + 1 {
        assert(s.skip(j + 2)[i - (j + 2)] == s[i]);
    }
}

/// A namespace has no colon, so an extension name's namespace ends at its first.
proof fn lemma_namespace_no_colon(s: Seq<u8>, k: int)
    requires
        spec_namespace(s),
        0 <= k < s.len(),
    ensures
        s[k] != b':',
{
    let i = choose|i: int| #[trigger] namespace_at(s, i);
    if k < i {
        assert(s.take(i)[k] == s[k]);
    } else if k > i + 1 {
        assert(s.skip(i + 2)[k - (i + 2)] == s[k]);
    }
}

/// An extension's namespace: its name and major version, such as `deadline/v1`.
pub fn is_namespace(s: &[u8]) -> (r: bool)
    ensures
        r == spec_namespace(s@),
{
    proof {
        assert(s@.take(s@.len() as int) =~= s@);
    }
    is_namespace_in(s, s.len())
}

/// Whether `s[..n]` is a namespace: a name, and a version after the last `/v`.
fn is_namespace_in(s: &[u8], n: usize) -> (r: bool)
    requires
        n <= s.len(),
    ensures
        r == spec_namespace(s@.take(n as int)),
{
    let ghost t = s@.take(n as int);
    if n < 2 {
        return false;
    }
    let mut i: usize = n - 2;
    loop
        invariant
            i + 2 <= n <= s.len(),
            t == s@.take(n as int),
            forall|j: int| i < j && j + 2 <= n ==> !(#[trigger] t[j] == b'/' && t[j + 1] == b'v'),
        decreases i,
    {
        if s[i] == b'/' && s[i + 1] == b'v' {
            proof {
                assert(t.take(i as int) =~= s@.subrange(0, i as int));
                assert(t.skip(i + 2) =~= s@.subrange(i + 2, n as int));
                assert forall|j: int| namespace_at(t, j) implies j == i by {
                    lemma_namespace_at_unique(t, i as int, j);
                    assert(t[j] == b'/' && t[j + 1] == b'v');
                }
            }
            let r = is_name(s, 0, i, b'-') && is_version(s, i + 2, n);
            proof {
                if r {
                    assert(namespace_at(t, i as int));
                }
            }
            return r;
        }
        if i == 0 {
            proof {
                assert forall|j: int| !namespace_at(t, j) by {
                    if namespace_at(t, j) {
                        assert(t[j] == b'/' && t[j + 1] == b'v');
                    }
                }
            }
            return false;
        }
        i = i - 1;
    }
}

/// A name an extension defines, qualified by its namespace: a failure reason such as
/// `deadline/v1:expired`, or the type of a call or result such as `reuse/v1:lookup`.
pub fn is_extension_name(s: &[u8]) -> (r: bool)
    ensures
        r == spec_extension_name(s@),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] != b':',
        decreases s.len() - i,
    {
        if s[i] == b':' {
            let r = is_namespace_in(s, i) && is_name(s, i + 1, s.len(), b'_');
            proof {
                assert(s@.skip(i + 1) =~= s@.subrange(i + 1, s@.len() as int));
                assert forall|j: int| extension_name_at(s@, j) implies j == i by {
                    if j > i {
                        assert(s@.take(j)[i as int] == s@[i as int]);
                        lemma_namespace_no_colon(s@.take(j), i as int);
                    }
                }
                if r {
                    assert(extension_name_at(s@, i as int));
                }
            }
            return r;
        }
        i = i + 1;
    }
    false
}

/// Lowercase letters and digits in `s[a..b]`, in runs joined by single separators.
fn is_name(s: &[u8], a: usize, b: usize, separator: u8) -> (r: bool)
    requires
        a <= b <= s.len(),
        !name_char(separator),
    ensures
        r == spec_name(s@.subrange(a as int, b as int), separator),
{
    let ghost t = s@.subrange(a as int, b as int);
    // Whether the last byte seen was a separator, or there was none.
    let mut after_separator = true;
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= s.len(),
            t == s@.subrange(a as int, b as int),
            !name_char(separator),
            after_separator == (i == a || s@[i - 1] == separator),
            i > a ==> name_char(s@[a as int]),
            forall|k: int| a <= k < i ==> name_char(#[trigger] s@[k]) || s@[k] == separator,
            forall|k: int| a <= k && k + 1 < i && #[trigger] s@[k] == separator ==> name_char(s@[k + 1]),
        decreases b - i,
    {
        let c = s[i];
        if c == separator {
            if after_separator {
                proof {
                    if i > a {
                        let k = i - 1 - a;
                        assert(t[k] == s@[i - 1]);
                        assert(t[k + 1] == s@[i as int]);
                        assert(!(name_char(t[k]) || (t[k] == separator && k + 1 < t.len()
                            && name_char(t[k + 1]))));
                    } else {
                        assert(t[0] == s@[i as int]);
                    }
                }
                return false;
            }
            after_separator = true;
        } else if (b'a' <= c && c <= b'z') || (b'0' <= c && c <= b'9') {
            after_separator = false;
        } else {
            proof {
                assert(t[i - a] == s@[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        if !after_separator {
            assert forall|k: int| 0 <= k < t.len() implies name_char(#[trigger] t[k]) || (t[k]
                == separator && k + 1 < t.len() && name_char(t[k + 1])) by {
                assert(t[k] == s@[a + k]);
                if k + 1 < t.len() {
                    assert(t[k + 1] == s@[a + k + 1]);
                }
            }
            assert(t[0] == s@[a as int]);
        } else if b > a {
            assert(t[b - 1 - a] == s@[b - 1]);
        }
    }
    !after_separator
}

/// A positive decimal number without leading zeros, in `s[a..b]`.
fn is_version(s: &[u8], a: usize, b: usize) -> (r: bool)
    requires
        a <= b <= s.len(),
    ensures
        r == spec_version(s@.subrange(a as int, b as int)),
{
    let ghost t = s@.subrange(a as int, b as int);
    if a == b || s[a] < b'1' || s[a] > b'9' {
        return false;
    }
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= s.len(),
            t == s@.subrange(a as int, b as int),
            forall|k: int| a <= k < i ==> b'0' <= #[trigger] s@[k] <= b'9',
        decreases b - i,
    {
        if s[i] < b'0' || s[i] > b'9' {
            proof {
                assert(t[i - a] == s@[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < t.len() implies b'0' <= #[trigger] t[k] <= b'9' by {
            assert(t[k] == s@[a + k]);
        }
    }
    true
}

} // verus!
