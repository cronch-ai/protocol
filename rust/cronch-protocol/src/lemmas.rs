//! Lemmas for the typed layer: sorted sequences, the sorted listing of a set of hashes, and
//! UTF-8.

#[cfg(verus_only)]
use crate::cbor::lemmas::*;
#[cfg(verus_only)]
use crate::cbor::spec::*;
#[cfg(verus_only)]
use crate::hash::Hash;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;

verus! {

broadcast use {crate::hash::lemma_hash_view_injective, crate::hash::lemma_hash_len};

pub open spec fn strict_order<T>(lt: spec_fn(T, T) -> bool) -> bool {
    &&& forall|x: T| !#[trigger] lt(x, x)
    &&& forall|x: T, y: T, z: T| #[trigger] lt(x, y) && #[trigger] lt(y, z) ==> lt(x, z)
}

/// Every item before every later one.
pub open spec fn sorted_by<T>(s: Seq<T>, lt: spec_fn(T, T) -> bool) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] lt(s[i], s[j])
}

/// A set has one sorted listing.
pub proof fn lemma_sorted_unique<T>(a: Seq<T>, b: Seq<T>, lt: spec_fn(T, T) -> bool)
    requires
        strict_order(lt),
        sorted_by(a, lt),
        sorted_by(b, lt),
        a.to_set() == b.to_set(),
    ensures
        a == b,
    decreases a.len(),
{
    broadcast use Seq::to_set_ensures;

    if a.len() == 0 {
        if b.len() > 0 {
            assert(b.to_set().contains(b[0]));
        }
        assert(a =~= b);
    } else {
        assert(b.to_set().contains(a[0]));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[0];
        assert(a.to_set().contains(b[0]));
        let k = choose|k: int| 0 <= k < a.len() && a[k] == b[0];
        if j > 0 {
            assert(lt(b[0], b[j]));
            if k > 0 {
                assert(lt(a[0], a[k]));
            }
            assert(false);
        }
        assert(a[0] == b[0]);
        let (a1, b1) = (a.drop_first(), b.drop_first());
        assert forall|x: T| a1.to_set().contains(x) == b1.to_set().contains(x) by {
            if a1.contains(x) {
                let i = choose|i: int| 0 <= i < a1.len() && a1[i] == x;
                assert(lt(a[0], a[i + 1]));
                assert(a.to_set().contains(a[i + 1]));
                assert(b.to_set().contains(x));
                let m = choose|m: int| 0 <= m < b.len() && b[m] == x;
                assert(m != 0);
                assert(b1[m - 1] == x);
            }
            if b1.contains(x) {
                let i = choose|i: int| 0 <= i < b1.len() && b1[i] == x;
                assert(lt(b[0], b[i + 1]));
                assert(b.to_set().contains(b[i + 1]));
                assert(a.to_set().contains(x));
                let m = choose|m: int| 0 <= m < a.len() && a[m] == x;
                assert(m != 0);
                assert(a1[m - 1] == x);
            }
        }
        assert(a1.to_set() =~= b1.to_set());
        assert forall|i: int, j: int| 0 <= i < j < a1.len() implies #[trigger] lt(a1[i], a1[j]) by {
            assert(lt(a[i + 1], a[j + 1]));
        }
        assert forall|i: int, j: int| 0 <= i < j < b1.len() implies #[trigger] lt(b1[i], b1[j]) by {
            assert(lt(b[i + 1], b[j + 1]));
        }
        lemma_sorted_unique(a1, b1, lt);
        assert(a =~= seq![a[0]] + a1);
        assert(b =~= seq![b[0]] + b1);
    }
}

// ---------------------------------------------------------------------------------------
// Hashes in order

pub open spec fn hash_lt() -> spec_fn(Hash, Hash) -> bool {
    |a: Hash, b: Hash| seq_lt(a@, b@)
}

pub proof fn lemma_hash_lt_strict()
    ensures
        strict_order(hash_lt()),
{
    assert forall|x: Hash| !#[trigger] hash_lt()(x, x) by {
        lemma_seq_lt_irreflexive(x@);
    }
    assert forall|x: Hash, y: Hash, z: Hash| #[trigger]
        hash_lt()(x, y) && #[trigger] hash_lt()(y, z) implies hash_lt()(x, z) by {
        lemma_seq_lt_transitive(x@, y@, z@);
    }
}

/// The hashes of a set in ascending order, as `context`, `deps` and `holes` list them.
pub open spec fn listing(s: Set<Hash>) -> Seq<Hash> {
    choose|q: Seq<Hash>| sorted_by(q, hash_lt()) && q.to_set() == s
}

/// The one listing of `s` sorted by `lt`, as `ext` lists its namespaces.
pub open spec fn listing_by<T>(s: Set<T>, lt: spec_fn(T, T) -> bool) -> Seq<T> {
    choose|q: Seq<T>| sorted_by(q, lt) && q.to_set() == s
}

pub proof fn lemma_listing_by<T>(s: Set<T>, q: Seq<T>, lt: spec_fn(T, T) -> bool)
    requires
        strict_order(lt),
        sorted_by(q, lt),
        q.to_set() == s,
    ensures
        listing_by(s, lt) == q,
{
    assert(exists|p: Seq<T>| sorted_by(p, lt) && p.to_set() == s);
    lemma_sorted_unique(listing_by(s, lt), q, lt);
}

spec fn hash_le() -> spec_fn(Hash, Hash) -> bool {
    |a: Hash, b: Hash| a == b || seq_lt(a@, b@)
}

proof fn lemma_hash_le_total()
    ensures
        total_ordering(hash_le()),
{
    assert forall|x: Hash, y: Hash| #[trigger]
        hash_le()(x, y) && #[trigger] hash_le()(y, x) implies x == y by {
        lemma_seq_lt_asymmetric(x@, y@);
    }
    assert forall|x: Hash, y: Hash, z: Hash| #[trigger]
        hash_le()(x, y) && #[trigger] hash_le()(y, z) implies hash_le()(x, z) by {
        if x != y && y != z {
            lemma_seq_lt_transitive(x@, y@, z@);
        }
    }
    assert forall|x: Hash, y: Hash| #[trigger] hash_le()(x, y) || hash_le()(y, x) by {
        lemma_seq_lt_total(x@, y@);
    }
}

pub proof fn lemma_listing_exists(s: Set<Hash>)
    requires
    ensures
        exists|q: Seq<Hash>| sorted_by(q, hash_lt()) && q.to_set() == s,
    decreases s.len(),
{
    broadcast use Seq::to_set_ensures;

    if s.len() == 0 {
        let q = Seq::<Hash>::empty();
        s.lemma_len0_is_empty();
        assert(q.to_set() =~= s);
    } else {
        lemma_hash_le_total();
        s.find_unique_minimal_ensures(hash_le());
        let m = s.find_unique_minimal(hash_le());
        s.lemma_minimal_equivalent_least(hash_le(), m);
        let rest = s.remove(m);
        lemma_listing_exists(rest);
        let r = choose|q: Seq<Hash>| sorted_by(q, hash_lt()) && q.to_set() == rest;
        let q = seq![m] + r;
        assert forall|i: int, j: int| 0 <= i < j < q.len() implies #[trigger] hash_lt()(
            q[i],
            q[j],
        ) by {
            if i == 0 {
                assert(r.to_set().contains(r[j - 1]));
                assert(s.contains(q[j]));
                assert(hash_le()(m, q[j]));
            } else {
                assert(hash_lt()(r[i - 1], r[j - 1]));
            }
        }
        assert forall|x: Hash| q.to_set().contains(x) == s.contains(x) by {
            if x != m {
                if r.contains(x) {
                    let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
                    assert(q[i + 1] == x);
                }
                if q.contains(x) {
                    let i = choose|i: int| 0 <= i < q.len() && q[i] == x;
                    assert(r[i - 1] == x);
                }
            } else {
                assert(q[0] == m);
            }
        }
        assert(q.to_set() =~= s);
    }
}

/// The listing of a finite set is its one sorted listing.
pub proof fn lemma_listing(s: Set<Hash>, q: Seq<Hash>)
    requires
        sorted_by(q, hash_lt()) && q.to_set() == s,
    ensures
        listing(s) == q,
{
    lemma_listing_exists(s);
    lemma_hash_lt_strict();
    lemma_sorted_unique(listing(s), q, hash_lt());
}

/// Each hash after the one before it is after every one before it.
pub proof fn lemma_listing_len(s: Set<Hash>)
    ensures
        listing(s).len() == s.len(),
{
    lemma_listing_exists(s);
    lemma_hash_lt_strict();
    let q = listing(s);
    assert(q.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < q.len() && 0 <= j < q.len() && i != j implies q[i]
            != q[j] by {
            if i < j {
                assert(hash_lt()(q[i], q[j]));
            } else {
                assert(hash_lt()(q[j], q[i]));
            }
        }
    }
    q.unique_seq_to_set();
}

pub proof fn lemma_sorted_by_chain<T>(s: Seq<T>, lt: spec_fn(T, T) -> bool)
    requires
        strict_order(lt),
        forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] lt(s[i], s[i + 1]),
    ensures
        sorted_by(s, lt),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() - 1 implies #[trigger] lt(t[i], t[i + 1]) by {
            assert(lt(s[i], s[i + 1]));
        }
        lemma_sorted_by_chain(t, lt);
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] lt(s[i], s[j]) by {
            let k = j - 1;
            assert(lt(s[k], s[k + 1]));
            if j < s.len() - 1 {
                assert(lt(t[i], t[j]));
            } else if i < k {
                assert(lt(t[i], t[k]));
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// UTF-8: the CBOR decoder accepts what `vstd` accepts

proof fn lemma_width_2(b0: u8, b1: u8)
    by (bit_vector)
    requires
        0xc0 <= b0 <= 0xdf,
        0x80 <= b1 <= 0xbf,
        0x80 <= ((((b0 & 0x1F) as u32) << 6) | ((b1 & 0x3f) as u32)),
    ensures
        0xC2 <= b0,
{
}

proof fn lemma_width_3(b0: u8, b1: u8, b2: u8)
    by (bit_vector)
    requires
        0xe0 <= b0 <= 0xef,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
        0x800 <= ((((b0 & 0x0F) as u32) << 12) | (((b1 & 0x3f) as u32) << 6) | ((b2
            & 0x3f) as u32)),
        !(0xD800 <= ((((b0 & 0x0F) as u32) << 12) | (((b1 & 0x3f) as u32) << 6) | ((b2
            & 0x3f) as u32)) <= 0xDFFF),
    ensures
        b0 == 0xE0 ==> 0xA0 <= b1,
        b0 == 0xED ==> b1 <= 0x9F,
{
}

proof fn lemma_width_4(b0: u8, b1: u8, b2: u8, b3: u8)
    by (bit_vector)
    requires
        0xf0 <= b0 <= 0xf7,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
        0x80 <= b3 <= 0xbf,
        0x10000 <= ((((b0 & 0x07) as u32) << 18) | (((b1 & 0x3f) as u32) << 12) | (((b2
            & 0x3f) as u32) << 6) | ((b3 & 0x3f) as u32)) <= 0x10ffff,
    ensures
        b0 <= 0xF4,
        b0 == 0xF0 ==> 0x90 <= b1,
        b0 == 0xF4 ==> b1 <= 0x8F,
{
}

proof fn lemma_utf8_from(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
        vstd::utf8::valid_utf8(s.subrange(i, s.len() as int)),
    ensures
        utf8_from(s, i),
    decreases s.len() - i,
{
    if i < s.len() {
        let t = s.subrange(i, s.len() as int);
        assert(t[0] == s[i]);
        assert(t.len() > 1 ==> t[1] == s[i + 1]);
        assert(t.len() > 2 ==> t[2] == s[i + 2]);
        assert(t.len() > 3 ==> t[3] == s[i + 3]);
        let l = vstd::utf8::length_of_first_scalar(t);
        if vstd::utf8::is_leading_byte_width_1(t[0]) {
        } else if vstd::utf8::is_leading_byte_width_2(t[0]) {
            lemma_width_2(t[0], t[1]);
        } else if vstd::utf8::is_leading_byte_width_3(t[0]) {
            lemma_width_3(t[0], t[1], t[2]);
        } else {
            lemma_width_4(t[0], t[1], t[2], t[3]);
        }
        assert(utf8_len(s, i) == l);
        assert(vstd::utf8::pop_first_scalar(t) =~= s.subrange(i + l, s.len() as int));
        lemma_utf8_from(s, i + l);
    }
}

/// The CBOR decoder accepts any UTF-8 that `vstd` accepts.
pub proof fn lemma_valid_utf8(s: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(s),
    ensures
        valid_utf8(s),
{
    assert(s.subrange(0, s.len() as int) =~= s);
    lemma_utf8_from(s, 0);
}

/// The CBOR decoder accepts the UTF-8 encoding of any string.
pub proof fn lemma_encode_utf8_valid(c: Seq<char>)
    ensures
        valid_utf8(vstd::utf8::encode_utf8(c)),
{
    vstd::utf8::encode_utf8_valid_utf8(c);
    lemma_valid_utf8(vstd::utf8::encode_utf8(c));
}

pub proof fn lemma_wf_entries_index(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        wf_entries(es, d),
    ensures
        forall|i: int| 0 <= i < es.len() ==> #[trigger] wf(es[i].1, d),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_wf_entries_index(es.drop_first(), d);
        assert forall|i: int| 0 <= i < es.len() implies #[trigger] wf(es[i].1, d) by {
            if i > 0 {
                assert(es[i] == es.drop_first()[i - 1]);
            }
        }
    }
}

pub(crate) proof fn lemma_wf_items_index(xs: Seq<SValue>, d: nat)
    requires
        wf_items(xs, d),
    ensures
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] wf(xs[i], d),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_wf_items_index(xs.drop_first(), d);
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] wf(xs[i], d) by {
            if i > 0 {
                assert(xs[i] == xs.drop_first()[i - 1]);
            }
        }
    }
}

pub(crate) proof fn lemma_wf_items_all(xs: Seq<SValue>, d: nat)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] wf(xs[i], d),
    ensures
        wf_items(xs, d),
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(wf(xs[0], d));
        assert forall|i: int| 0 <= i < xs.len() - 1 implies #[trigger] wf(xs.drop_first()[i], d) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
        }
        lemma_wf_items_all(xs.drop_first(), d);
    }
}

} // verus!
