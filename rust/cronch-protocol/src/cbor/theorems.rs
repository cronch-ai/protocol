//! The profile's invariants, as theorems about the specification. With the executable
//! decoder and encoder proved equal to `parse` and `enc`, they hold of the code too.
//!
//! - **Canonical only** (`theorem_canonical`): whatever the decoder accepts is a well-formed
//!   value, and the input is exactly that value's encoding. So every value has one accepted
//!   encoding, and a content hash names a value, not a way of writing it.
//! - **Round trip** (`theorem_round_trip`): the decoder accepts the encoding of every
//!   well-formed value, and gives back that value. So the encoding is injective.
//! - **Totality** needs no theorem: the decoder is verified code, which cannot panic, overflow
//!   or fail to terminate.

#[cfg(verus_only)]
use super::lemmas::*;
#[cfg(verus_only)]
use super::spec::*;
use vstd::prelude::*;

verus! {

proof fn lemma_split(s: Seq<u8>, p: int, a: Seq<u8>, b: Seq<u8>)
    requires
        0 <= p,
        p + a.len() + b.len() <= s.len(),
        s.subrange(p, p + a.len() + b.len()) == a + b,
    ensures
        s.subrange(p, p + a.len()) == a,
        s.subrange(p + a.len(), p + a.len() + b.len()) == b,
{
    let ab = a + b;
    assert(s.subrange(p, p + a.len()) =~= ab.subrange(0, a.len() as int));
    assert(ab.subrange(0, a.len() as int) =~= a);
    assert(s.subrange(p + a.len(), p + a.len() + b.len()) =~= ab.subrange(
        a.len() as int,
        ab.len() as int,
    ));
    assert(ab.subrange(a.len() as int, ab.len() as int) =~= b);
}

proof fn lemma_join(s: Seq<u8>, p: int, q: int, r: int)
    requires
        0 <= p <= q <= r <= s.len(),
    ensures
        s.subrange(p, r) == s.subrange(p, q) + s.subrange(q, r),
{
    assert(s.subrange(p, r) =~= s.subrange(p, q) + s.subrange(q, r));
}

// ---------------------------------------------------------------------------------------
// Soundness: what `parse` accepts is well formed, and the bytes it read are its encoding

pub proof fn lemma_parse_sound(s: Seq<u8>, p: int, d: nat)
    requires
        parse(s, p, d) is Some,
    ensures
        ({
            let (v, q) = parse(s, p, d)->Some_0;
            &&& p < q <= s.len()
            &&& wf(v, d)
            &&& s.subrange(p, q) == enc(v)
        }),
    decreases d, 0nat,
{
    let (m, n, q) = read_head(s, p)->Some_0;
    lemma_read_head_sound(s, p);
    let (v, r) = parse(s, p, d)->Some_0;
    if m == 0 {
    } else if m == 2 || m == 3 {
        lemma_join(s, p, q, r);
    } else if m == 4 {
        lemma_parse_items_sound(s, q, n, (d - 1) as nat);
        lemma_join(s, p, q, r);
    } else if m == 6 {
        lemma_read_head_sound(s, q);
        let (bm, bn, bq) = read_head(s, q)->Some_0;
        lemma_join(s, q, bq, r);
        lemma_join(s, p, q, r);
    } else {
        lemma_parse_entries_sound(s, q, n, (d - 1) as nat, None);
        lemma_join(s, p, q, r);
    }
}

pub proof fn lemma_parse_items_sound(s: Seq<u8>, p: int, k: nat, d: nat)
    requires
        0 <= p <= s.len(),
        parse_items(s, p, k, d) is Some,
    ensures
        ({
            let (xs, q) = parse_items(s, p, k, d)->Some_0;
            &&& p <= q <= s.len()
            &&& xs.len() == k
            &&& wf_items(xs, d)
            &&& s.subrange(p, q) == enc_items(xs)
        }),
    decreases d, k + 1,
{
    let (xs, t) = parse_items(s, p, k, d)->Some_0;
    if k == 0 {
        assert(s.subrange(p, p) =~= Seq::<u8>::empty());
    } else {
        lemma_parse_sound(s, p, d);
        let (v, q) = parse(s, p, d)->Some_0;
        lemma_parse_items_sound(s, q, (k - 1) as nat, d);
        let (rest, r) = parse_items(s, q, (k - 1) as nat, d)->Some_0;
        assert(xs == seq![v] + rest);
        assert(xs[0] == v);
        assert(xs.drop_first() =~= rest);
        lemma_join(s, p, q, r);
    }
}

pub proof fn lemma_parse_entries_sound(
    s: Seq<u8>,
    p: int,
    k: nat,
    d: nat,
    prev: Option<Seq<u8>>,
)
    requires
        0 <= p <= s.len(),
        parse_entries(s, p, k, d, prev) is Some,
    ensures
        ({
            let (es, q) = parse_entries(s, p, k, d, prev)->Some_0;
            &&& p <= q <= s.len()
            &&& es.len() == k
            &&& wf_entries(es, d)
            &&& (prev is Some && k > 0 ==> key_lt(prev->Some_0, es[0].0))
            &&& s.subrange(p, q) == enc_entries(es)
        }),
    decreases d, k + 1,
{
    let (es, t) = parse_entries(s, p, k, d, prev)->Some_0;
    if k == 0 {
        assert(s.subrange(p, p) =~= Seq::<u8>::empty());
    } else {
        let (key, q) = read_string(s, p, 3)->Some_0;
        let (m, n, h) = read_head(s, p)->Some_0;
        lemma_read_head_sound(s, p);
        lemma_join(s, p, h, q);
        assert(s.subrange(p, q) == enc_key(key));
        lemma_parse_sound(s, q, d);
        let (v, r) = parse(s, q, d)->Some_0;
        lemma_parse_entries_sound(s, r, (k - 1) as nat, d, Some(key));
        let (rest, u) = parse_entries(s, r, (k - 1) as nat, d, Some(key))->Some_0;
        assert(es == seq![(key, v)] + rest);
        assert(es[0] == (key, v));
        assert(es.drop_first() =~= rest);
        if es.len() > 1 {
            assert(es[1] == rest[0]);
        }
        lemma_join(s, p, q, r);
        lemma_join(s, p, r, u);
        assert(s.subrange(p, u) =~= enc_key(key) + enc(v) + enc_entries(rest));
    }
}

// ---------------------------------------------------------------------------------------
// Completeness: `parse` reads back every well-formed value's encoding

pub proof fn lemma_parse_complete(s: Seq<u8>, p: int, d: nat, v: SValue)
    requires
        wf(v, d),
        0 <= p,
        p + enc(v).len() <= s.len(),
        s.subrange(p, p + enc(v).len()) == enc(v),
    ensures
        parse(s, p, d) == Some((v, p + enc(v).len())),
    decreases v,
{
    match v {
        SValue::Uint(n) => {
            lemma_read_head_complete(s, p, 0, n);
        },
        SValue::Bytes(b) => {
            let h = head(2, b.len());
            lemma_split(s, p, h, b);
            lemma_read_head_complete(s, p, 2, b.len());
        },
        SValue::Text(t) => {
            let h = head(3, t.len());
            lemma_split(s, p, h, t);
            lemma_read_head_complete(s, p, 3, t.len());
        },
        SValue::Array(xs) => {
            let h = head(4, xs.len());
            let e = enc_items(xs);
            lemma_split(s, p, h, e);
            lemma_read_head_complete(s, p, 4, xs.len());
            lemma_parse_items_complete(s, p + h.len(), (d - 1) as nat, xs);
        },
        SValue::Link(b) => {
            let h = head(6, LINK_TAG as nat);
            let bh = head(2, b.len());
            assert(enc(v) =~= h + (bh + b));
            lemma_split(s, p, h, bh + b);
            lemma_read_head_complete(s, p, 6, LINK_TAG as nat);
            lemma_split(s, p + h.len(), bh, b);
            lemma_read_head_complete(s, p + h.len(), 2, b.len());
            assert(enc(v) =~= h + (bh + b));
        },
        SValue::Map(es) => {
            let h = head(5, es.len());
            let e = enc_entries(es);
            lemma_split(s, p, h, e);
            lemma_read_head_complete(s, p, 5, es.len());
            lemma_parse_entries_complete(s, p + h.len(), (d - 1) as nat, None, es);
        },
    }
}

pub proof fn lemma_parse_items_complete(s: Seq<u8>, p: int, d: nat, xs: Seq<SValue>)
    requires
        wf_items(xs, d),
        0 <= p,
        p + enc_items(xs).len() <= s.len(),
        s.subrange(p, p + enc_items(xs).len()) == enc_items(xs),
    ensures
        parse_items(s, p, xs.len(), d) == Some((xs, p + enc_items(xs).len())),
    decreases xs,
{
    if xs.len() == 0 {
        assert(xs =~= Seq::<SValue>::empty());
    } else {
        let a = enc(xs[0]);
        let b = enc_items(xs.drop_first());
        lemma_split(s, p, a, b);
        lemma_parse_complete(s, p, d, xs[0]);
        lemma_parse_items_complete(s, p + a.len(), d, xs.drop_first());
        assert(seq![xs[0]] + xs.drop_first() =~= xs);
    }
}

pub proof fn lemma_parse_entries_complete(
    s: Seq<u8>,
    p: int,
    d: nat,
    prev: Option<Seq<u8>>,
    es: Seq<(Seq<u8>, SValue)>,
)
    requires
        wf_entries(es, d),
        prev is Some && es.len() > 0 ==> key_lt(prev->Some_0, es[0].0),
        0 <= p,
        p + enc_entries(es).len() <= s.len(),
        s.subrange(p, p + enc_entries(es).len()) == enc_entries(es),
    ensures
        parse_entries(s, p, es.len(), d, prev) == Some((es, p + enc_entries(es).len())),
    decreases es,
{
    if es.len() == 0 {
        assert(es =~= Seq::<(Seq<u8>, SValue)>::empty());
    } else {
        let (key, v) = es[0];
        let rest = es.drop_first();
        let h = head(3, key.len());
        let kv = enc_key(key) + enc(v);
        let b = enc_entries(rest);
        lemma_split(s, p, kv, b);
        lemma_split(s, p, enc_key(key), enc(v));
        lemma_split(s, p, h, key);
        lemma_read_head_complete(s, p, 3, key.len());
        let q = p + enc_key(key).len();
        assert(read_string(s, p, 3) == Some((key, q)));
        lemma_parse_complete(s, q, d, v);
        if rest.len() > 0 {
            assert(rest[0] == es[1]);
        }
        lemma_parse_entries_complete(s, p + kv.len(), d, Some(key), rest);
        assert(seq![(key, v)] + rest =~= es);
    }
}

// ---------------------------------------------------------------------------------------
// The invariants

/// Canonical only: the decoder accepts only well-formed values, each in its one encoding.
pub proof fn theorem_canonical(s: Seq<u8>)
    requires
        decode_spec(s) is Some,
    ensures
        wf(decode_spec(s)->Some_0, MAX_DEPTH as nat),
        enc(decode_spec(s)->Some_0) == s,
{
    lemma_parse_sound(s, 0, MAX_DEPTH as nat);
    assert(s.subrange(0, s.len() as int) =~= s);
}

/// Round trip: the decoder gives back every well-formed value from its encoding.
pub proof fn theorem_round_trip(v: SValue)
    requires
        wf(v, MAX_DEPTH as nat),
    ensures
        decode_spec(enc(v)) == Some(v),
{
    let s = enc(v);
    assert(s.subrange(0, s.len() as int) =~= s);
    lemma_parse_complete(s, 0, MAX_DEPTH as nat, v);
}

/// The encoding is injective on well-formed values.
pub proof fn theorem_injective(a: SValue, b: SValue)
    requires
        wf(a, MAX_DEPTH as nat),
        wf(b, MAX_DEPTH as nat),
        enc(a) == enc(b),
    ensures
        a == b,
{
    theorem_round_trip(a);
    theorem_round_trip(b);
}

} // verus!
