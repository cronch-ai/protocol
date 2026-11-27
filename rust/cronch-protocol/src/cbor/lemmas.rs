//! Lemmas about the specification's building blocks: big-endian integers, heads, byte-string
//! order and encodings of sequences.

#[cfg(verus_only)]
use super::spec::*;
#[cfg(verus_only)]
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

pub proof fn lemma_pow256_values()
    ensures
        pow256(0) == 1,
        pow256(1) == 0x100,
        pow256(2) == 0x1_0000,
        pow256(4) == 0x1_0000_0000,
        pow256(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(pow256, 9);
}

pub proof fn lemma_pow256_positive(w: nat)
    ensures
        pow256(w) > 0,
    decreases w,
{
    if w > 0 {
        lemma_pow256_positive((w - 1) as nat);
    }
}

pub proof fn lemma_pow256_monotone(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow256(a) <= pow256(b),
    decreases b,
{
    if a < b {
        lemma_pow256_monotone(a, (b - 1) as nat);
        lemma_pow256_positive((b - 1) as nat);
    }
}

pub proof fn lemma_be_len(n: nat, w: nat)
    ensures
        be(n, w).len() == w,
    decreases w,
{
    if w > 0 {
        lemma_be_len(n / 256, (w - 1) as nat);
    }
}

pub proof fn lemma_be_val_bound(s: Seq<u8>)
    ensures
        be_val(s) < pow256(s.len()),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_be_val_bound(t);
        let a = be_val(t);
        let p = pow256(t.len());
        let b = s.last() as nat;
        assert(a * 256 + b < 256 * p) by (nonlinear_arith)
            requires
                a < p,
                b < 256,
        ;
    }
}

/// Big-endian bytes are their value's big-endian bytes.
pub proof fn lemma_be_of_val(s: Seq<u8>)
    ensures
        be(be_val(s), s.len()) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        let a = be_val(t);
        let b = s.last() as nat;
        let n = be_val(s);
        assert(n == a * 256 + b);
        lemma_fundamental_div_mod_converse(n as int, 256, a as int, b as int);
        lemma_be_of_val(t);
        assert(be(n, s.len()) =~= s);
    }
}

/// The value of `w` big-endian bytes of `n` is `n` modulo 256^w.
pub proof fn lemma_be_val_be(n: nat, w: nat)
    ensures
        be_val(be(n, w)) == n % pow256(w),
    decreases w,
{
    if w == 0 {
        assert(be(n, 0) =~= Seq::<u8>::empty());
    } else {
        let w1 = (w - 1) as nat;
        lemma_be_val_be(n / 256, w1);
        let s = be(n, w);
        assert(s.drop_last() =~= be(n / 256, w1));
        lemma_pow256_positive(w1);
        lemma_breakdown(n as int, 256, pow256(w1) as int);
        assert(be_val(s) == ((n / 256) % pow256(w1)) * 256 + n % 256);
        assert(256 * ((n / 256) % pow256(w1)) == ((n / 256) % pow256(w1)) * 256) by (
        nonlinear_arith);
    }
}

pub proof fn lemma_head_len(major: u8, n: nat)
    ensures
        head(major, n).len() == 1 + arg_width(n),
{
    lemma_be_len(n, arg_width(n));
}

/// A canonical head that `read_head` accepts is exactly `head` of what it read.
pub proof fn lemma_read_head_sound(s: Seq<u8>, p: int)
    requires
        read_head(s, p) is Some,
    ensures
        ({
            let (m, n, q) = read_head(s, p)->Some_0;
            &&& p < q <= s.len()
            &&& m < 8
            &&& n < limit()
            &&& q == p + head(m, n).len()
            &&& s.subrange(p, q) == head(m, n)
        }),
{
    let (m, n, q) = read_head(s, p)->Some_0;
    let b = s[p];
    let info = (b % 32) as nat;
    lemma_pow256_values();
    lemma_head_len(m, n);
    if info < 24 {
        assert(be(n, 0) =~= Seq::<u8>::empty());
        assert(s.subrange(p, q) =~= head(m, n));
    } else {
        let w = info_width(info);
        let bytes = s.subrange(p + 1, p + 1 + w);
        lemma_be_val_bound(bytes);
        assert(arg_width(n) == w);
        assert(arg_info(n) == info);
        lemma_be_of_val(bytes);
        assert(s.subrange(p, q) =~= seq![b] + bytes);
        assert(s.subrange(p, q) =~= head(m, n));
    }
}

/// `read_head` reads back any head.
pub proof fn lemma_read_head_complete(s: Seq<u8>, p: int, m: u8, n: nat)
    requires
        m < 8,
        n < limit(),
        0 <= p,
        p + head(m, n).len() <= s.len(),
        s.subrange(p, p + head(m, n).len()) == head(m, n),
    ensures
        read_head(s, p) == Some((m, n, p + head(m, n).len())),
{
    lemma_pow256_values();
    lemma_head_len(m, n);
    let h = head(m, n);
    assert(s[p] == h[0]);
    let w = arg_width(n);
    if w > 0 {
        lemma_be_len(n, w);
        assert(s.subrange(p + 1, p + 1 + w) =~= h.subrange(1, 1 + w as int));
        assert(h.subrange(1, 1 + w as int) =~= be(n, w));
        lemma_be_val_be(n, w);
        lemma_small_mod(n, pow256(w));
    }
}

/// `seq_lt` is a strict total order.
pub proof fn lemma_seq_lt_irreflexive(a: Seq<u8>)
    ensures
        !seq_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_seq_lt_irreflexive(a.drop_first());
    }
}

pub proof fn lemma_seq_lt_asymmetric(a: Seq<u8>, b: Seq<u8>)
    ensures
        !(seq_lt(a, b) && seq_lt(b, a)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_seq_lt_asymmetric(a.drop_first(), b.drop_first());
    }
}

pub proof fn lemma_seq_lt_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        seq_lt(a, b),
        seq_lt(b, c),
    ensures
        seq_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_seq_lt_transitive(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

pub proof fn lemma_seq_lt_total(a: Seq<u8>, b: Seq<u8>)
    ensures
        a == b || seq_lt(a, b) || seq_lt(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_seq_lt_total(a.drop_first(), b.drop_first());
        if a.drop_first() == b.drop_first() {
            assert(a =~= seq![a[0]] + a.drop_first());
            assert(b =~= seq![b[0]] + b.drop_first());
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

/// A common prefix does not change the order.
pub proof fn lemma_seq_lt_prefix(p: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    ensures
        seq_lt(p + a, p + b) == seq_lt(a, b),
    decreases p.len(),
{
    if p.len() > 0 {
        assert((p + a).drop_first() =~= p.drop_first() + a);
        assert((p + b).drop_first() =~= p.drop_first() + b);
        lemma_seq_lt_prefix(p.drop_first(), a, b);
    } else {
        assert(p + a =~= a);
        assert(p + b =~= b);
    }
}

/// Of two sequences of the same length, the one less where they first differ is less, whatever
/// follows.
pub proof fn lemma_seq_lt_suffix(a: Seq<u8>, b: Seq<u8>, x: Seq<u8>, y: Seq<u8>)
    requires
        a.len() == b.len(),
        seq_lt(a, b),
    ensures
        seq_lt(a + x, b + y),
    decreases a.len(),
{
    if a[0] == b[0] {
        assert((a + x).drop_first() =~= a.drop_first() + x);
        assert((b + y).drop_first() =~= b.drop_first() + y);
        lemma_seq_lt_suffix(a.drop_first(), b.drop_first(), x, y);
    }
}

pub proof fn lemma_enc_items_push(xs: Seq<SValue>, x: SValue)
    ensures
        enc_items(xs.push(x)) == enc_items(xs) + enc(x),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs.push(x).drop_first() =~= Seq::<SValue>::empty());
        reveal_with_fuel(enc_items, 2);
        assert(enc_items(xs.push(x)) =~= enc(x));
    } else {
        assert(xs.push(x).drop_first() =~= xs.drop_first().push(x));
        lemma_enc_items_push(xs.drop_first(), x);
        assert(enc_items(xs.push(x)) =~= enc_items(xs) + enc(x));
    }
}

pub proof fn lemma_enc_entries_push(es: Seq<(Seq<u8>, SValue)>, e: (Seq<u8>, SValue))
    ensures
        enc_entries(es.push(e)) == enc_entries(es) + enc_key(e.0) + enc(e.1),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(es.push(e).drop_first() =~= Seq::<(Seq<u8>, SValue)>::empty());
        reveal_with_fuel(enc_entries, 2);
        assert(enc_entries(es.push(e)) =~= enc_key(e.0) + enc(e.1));
    } else {
        assert(es.push(e).drop_first() =~= es.drop_first().push(e));
        lemma_enc_entries_push(es.drop_first(), e);
        assert(enc_entries(es.push(e)) =~= enc_entries(es) + enc_key(e.0) + enc(e.1));
    }
}

} // verus!
