//! The decoder, proved equal to the specification's `parse`. Being verified, it also never
//! panics, overflows or fails to terminate, on any input.

#[cfg(verus_only)]
use super::lemmas::*;
#[cfg(verus_only)]
use super::spec::*;
use super::spec::{LINK_LEN, LINK_TAG};
use super::value::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

pub open spec fn view_result(r: Option<(Value, usize)>) -> Option<(SValue, int)> {
    match r {
        Some((v, q)) => Some((view_value(v), q as int)),
        None => None,
    }
}

pub open spec fn join_items(prefix: Seq<SValue>, o: Option<(Seq<SValue>, int)>) -> Option<
    (Seq<SValue>, int),
> {
    match o {
        Some((xs, r)) => Some((prefix + xs, r)),
        None => None,
    }
}

pub open spec fn join_entries(
    prefix: Seq<(Seq<u8>, SValue)>,
    o: Option<(Seq<(Seq<u8>, SValue)>, int)>,
) -> Option<(Seq<(Seq<u8>, SValue)>, int)> {
    match o {
        Some((es, r)) => Some((prefix + es, r)),
        None => None,
    }
}

fn read_head_exec(input: &[u8], p: usize) -> (r: Option<(u8, u64, usize)>)
    ensures
        match r {
            Some((m, n, q)) => read_head(input@, p as int) == Some((m, n as nat, q as int)),
            None => read_head(input@, p as int) is None,
        },
        r matches Some((m, n, q)) ==> q <= input.len(),
{
    if p >= input.len() {
        return None;
    }
    let b = input[p];
    let major = b / 32;
    let info = b % 32;
    if info < 24 {
        return Some((major, info as u64, p + 1));
    }
    if info > 27 {
        return None;
    }
    let w: usize = if info == 24 {
        1
    } else if info == 25 {
        2
    } else if info == 26 {
        4
    } else {
        8
    };
    if w > input.len() - p - 1 {
        return None;
    }
    let ghost s = input@;
    let start = p + 1;
    let mut n: u64 = 0;
    let mut i: usize = 0;
    proof {
        lemma_pow256_values();
        assert(s.subrange(start as int, start as int) =~= Seq::<u8>::empty());
    }
    while i < w
        invariant
            start + w <= input.len(),
            s == input@,
            w <= 8,
            i <= w,
            n == be_val(s.subrange(start as int, start + i)),
            n < pow256(i as nat),
            pow256(8) == 0x1_0000_0000_0000_0000,
        decreases w - i,
    {
        let ghost prefix = s.subrange(start as int, start + i);
        let ghost next = s.subrange(start as int, start + i + 1);
        assert(next.drop_last() =~= prefix);
        let byte = input[start + i];
        proof {
            lemma_pow256_monotone((i + 1) as nat, 8);
            let p0 = pow256(i as nat);
            assert(n * 256 + byte < 256 * p0) by (nonlinear_arith)
                requires
                    n < p0,
                    byte < 256,
            ;
        }
        n = n * 256 + byte as u64;
        i = i + 1;
    }
    let min: u64 = if info == 24 {
        24
    } else if info == 25 {
        0x100
    } else if info == 26 {
        0x1_0000
    } else {
        0x1_0000_0000
    };
    if n < min {
        return None;
    }
    Some((major, n, start + w))
}

fn copy_range(input: &[u8], a: usize, b: usize) -> (r: Vec<u8>)
    requires
        a <= b <= input.len(),
    ensures
        r@ == input@.subrange(a as int, b as int),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= input.len(),
            out@ == input@.subrange(a as int, i as int),
        decreases b - i,
    {
        out.push(input[i]);
        i = i + 1;
        assert(out@ =~= input@.subrange(a as int, i as int));
    }
    assert(out@ =~= input@.subrange(a as int, b as int));
    out
}

/// The length of the UTF-8 sequence at `i` in `input[start..end]`, as `utf8_len` gives it.
// `start` is only read by the specification.
#[allow(unused_variables)]
fn utf8_len_exec(input: &[u8], start: usize, end: usize, i: usize) -> (r: usize)
    requires
        start <= i < end <= input.len(),
    ensures
        r == utf8_len(input@.subrange(start as int, end as int), i - start),
        r <= 4,
{
    let ghost t = input@.subrange(start as int, end as int);
    let ghost j = i - start;
    assert(t[j] == input[i as int]);
    let b0 = input[i];
    if b0 <= 0x7F {
        1
    } else if 0xC2 <= b0 && b0 <= 0xDF {
        if end - i > 1 && 0x80 <= input[i + 1] && input[i + 1] <= 0xBF {
            assert(t[j + 1] == input[i + 1]);
            2
        } else {
            0
        }
    } else if 0xE0 <= b0 && b0 <= 0xEF {
        let lo: u8 = if b0 == 0xE0 {
            0xA0
        } else {
            0x80
        };
        let hi: u8 = if b0 == 0xED {
            0x9F
        } else {
            0xBF
        };
        if end - i > 2 && lo <= input[i + 1] && input[i + 1] <= hi && 0x80 <= input[i + 2]
            && input[i + 2] <= 0xBF {
            assert(t[j + 1] == input[i + 1]);
            assert(t[j + 2] == input[i + 2]);
            3
        } else {
            proof {
                if end - i > 2 {
                    assert(t[j + 1] == input[i + 1]);
                    assert(t[j + 2] == input[i + 2]);
                }
            }
            0
        }
    } else if 0xF0 <= b0 && b0 <= 0xF4 {
        let lo: u8 = if b0 == 0xF0 {
            0x90
        } else {
            0x80
        };
        let hi: u8 = if b0 == 0xF4 {
            0x8F
        } else {
            0xBF
        };
        if end - i > 3 && lo <= input[i + 1] && input[i + 1] <= hi && 0x80 <= input[i + 2]
            && input[i + 2] <= 0xBF && 0x80 <= input[i + 3] && input[i + 3] <= 0xBF {
            assert(t[j + 1] == input[i + 1]);
            assert(t[j + 2] == input[i + 2]);
            assert(t[j + 3] == input[i + 3]);
            4
        } else {
            proof {
                if end - i > 3 {
                    assert(t[j + 1] == input[i + 1]);
                    assert(t[j + 2] == input[i + 2]);
                    assert(t[j + 3] == input[i + 3]);
                }
            }
            0
        }
    } else {
        0
    }
}

fn valid_utf8_exec(input: &[u8], start: usize, end: usize) -> (r: bool)
    requires
        start <= end <= input.len(),
    ensures
        r == valid_utf8(input@.subrange(start as int, end as int)),
{
    let ghost t = input@.subrange(start as int, end as int);
    let mut i = start;
    while i < end
        invariant
            start <= i <= end <= input.len(),
            t == input@.subrange(start as int, end as int),
            valid_utf8(t) == utf8_from(t, i - start),
        decreases end - i,
    {
        let l = utf8_len_exec(input, start, end, i);
        if l == 0 {
            return false;
        }
        i = i + l;
    }
    true
}

/// Whether `input[a0..a1]` comes strictly before `input[b0..b1]`.
pub(crate) fn slice_lt(input: &[u8], a0: usize, a1: usize, b0: usize, b1: usize) -> (r: bool)
    requires
        a0 <= a1 <= input.len(),
        b0 <= b1 <= input.len(),
    ensures
        r == seq_lt(input@.subrange(a0 as int, a1 as int), input@.subrange(b0 as int, b1 as int)),
{
    let ghost s = input@;
    let mut i: usize = 0;
    while a0 + i < a1 && b0 + i < b1
        invariant
            a0 + i <= a1 <= input.len(),
            b0 + i <= b1 <= input.len(),
            s == input@,
            seq_lt(s.subrange(a0 as int, a1 as int), s.subrange(b0 as int, b1 as int)) == seq_lt(
                s.subrange(a0 + i, a1 as int),
                s.subrange(b0 + i, b1 as int),
            ),
        decreases a1 - a0 - i,
    {
        let x = input[a0 + i];
        let y = input[b0 + i];
        let ghost sa = s.subrange(a0 + i, a1 as int);
        let ghost sb = s.subrange(b0 + i, b1 as int);
        assert(sa[0] == x && sb[0] == y);
        if x != y {
            return x < y;
        }
        assert(sa.drop_first() =~= s.subrange(a0 + i + 1, a1 as int));
        assert(sb.drop_first() =~= s.subrange(b0 + i + 1, b1 as int));
        i = i + 1;
    }
    b0 + i < b1
}

/// Decodes one item at `p`, nested at most `d` deep.
pub fn decode_item(input: &[u8], p: usize, d: usize) -> (r: Option<(Value, usize)>)
    ensures
        view_result(r) == parse(input@, p as int, d as nat),
        r matches Some((v, q)) ==> q <= input.len(),
    decreases d,
{
    let ghost s = input@;
    let (m, n, q) = match read_head_exec(input, p) {
        None => return None,
        Some(h) => h,
    };
    if m == 0 {
        return Some((Value::Uint(n), q));
    }
    if m == 2 || m == 3 {
        if n > (input.len() - q) as u64 {
            return None;
        }
        let end = q + n as usize;
        let bytes = copy_range(input, q, end);
        if m == 2 {
            return Some((Value::Bytes(bytes), end));
        }
        if !valid_utf8_exec(input, q, end) {
            return None;
        }
        return Some((Value::Text(bytes), end));
    }
    if m == 4 {
        if d == 0 {
            return None;
        }
        let ghost d1 = (d - 1) as nat;
        let mut items: Vec<Value> = Vec::new();
        let mut pos = q;
        let mut k: u64 = 0;
        assert(view_items(items@) =~= Seq::<SValue>::empty());
        assert(join_items(Seq::empty(), parse_items(s, q as int, n as nat, d1)) =~= parse_items(
            s,
            q as int,
            n as nat,
            d1,
        ));
        while k < n
            invariant
                s == input@,
                d > 0,
                d1 == d - 1,
                k <= n,
                pos <= input.len(),
                read_head(s, p as int) == Some((4u8, n as nat, q as int)),
                parse_items(s, q as int, n as nat, d1) == join_items(
                    view_items(items@),
                    parse_items(s, pos as int, (n - k) as nat, d1),
                ),
            decreases n - k,
        {
            let ghost rest = (n - k - 1) as nat;
            match decode_item(input, pos, d - 1) {
                None => {
                    assert(parse_items(s, pos as int, (n - k) as nat, d1) is None);
                    return None;
                },
                Some((v, r)) => {
                    proof {
                        let pre = view_items(items@);
                        lemma_view_items_push(items@, v);
                        match parse_items(s, r as int, rest, d1) {
                            Some((xs, t)) => {
                                assert(pre + (seq![view_value(v)] + xs) =~= pre.push(
                                    view_value(v),
                                ) + xs);
                            },
                            None => {},
                        }
                    }
                    items.push(v);
                    pos = r;
                },
            }
            k = k + 1;
        }
        assert(view_items(items@) + Seq::<SValue>::empty() =~= view_items(items@));
        return Some((Value::Array(items), pos));
    }
    if m == 5 {
        if d == 0 {
            return None;
        }
        let ghost d1 = (d - 1) as nat;
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        let mut pos = q;
        let mut k: u64 = 0;
        let mut prev: Option<(usize, usize)> = None;
        let ghost mut prev_key: Option<Seq<u8>> = None;
        assert(view_entries(entries@) =~= Seq::<(Seq<u8>, SValue)>::empty());
        assert(join_entries(Seq::empty(), parse_entries(s, q as int, n as nat, d1, None))
            =~= parse_entries(s, q as int, n as nat, d1, None));
        while k < n
            invariant
                s == input@,
                d > 0,
                d1 == d - 1,
                k <= n,
                pos <= input.len(),
                read_head(s, p as int) == Some((5u8, n as nat, q as int)),
                parse_entries(s, q as int, n as nat, d1, None) == join_entries(
                    view_entries(entries@),
                    parse_entries(s, pos as int, (n - k) as nat, d1, prev_key),
                ),
                prev is None <==> prev_key is None,
                prev matches Some((a, b)) ==> a <= b <= input.len() && s.subrange(
                    a as int,
                    b as int,
                ) == enc_key(prev_key->Some_0),
            decreases n - k,
        {
            let ghost rest = (n - k - 1) as nat;
            let kstart = pos;
            let (km, kn, kq) = match read_head_exec(input, pos) {
                None => {
                    assert(parse_entries(s, pos as int, (n - k) as nat, d1, prev_key) is None);
                    return None;
                },
                Some(h) => h,
            };
            if km != 3 || kn > (input.len() - kq) as u64 {
                assert(read_string(s, pos as int, 3) is None);
                assert(parse_entries(s, pos as int, (n - k) as nat, d1, prev_key) is None);
                return None;
            }
            let kend = kq + kn as usize;
            let ghost key = s.subrange(kq as int, kend as int);
            proof {
                lemma_read_head_sound(s, kstart as int);
                assert(s.subrange(kstart as int, kend as int) =~= head(3, kn as nat) + key);
            }
            assert(read_string(s, pos as int, 3) == Some((key, kend as int)));
            if !valid_utf8_exec(input, kq, kend) {
                assert(parse_entries(s, pos as int, (n - k) as nat, d1, prev_key) is None);
                return None;
            }
            if let Some((a, b)) = prev {
                if !slice_lt(input, a, b, kstart, kend) {
                    assert(!key_lt(prev_key->Some_0, key));
                    assert(parse_entries(s, pos as int, (n - k) as nat, d1, prev_key) is None);
                    return None;
                }
            }
            let key_bytes = copy_range(input, kq, kend);
            match decode_item(input, kend, d - 1) {
                None => {
                    assert(parse_entries(s, pos as int, (n - k) as nat, d1, prev_key) is None);
                    return None;
                },
                Some((v, r)) => {
                    proof {
                        let pre = view_entries(entries@);
                        lemma_view_entries_push(entries@, (key_bytes, v));
                        match parse_entries(s, r as int, rest, d1, Some(key)) {
                            Some((es, t)) => {
                                assert(pre + (seq![(key, view_value(v))] + es) =~= pre.push(
                                    (key, view_value(v)),
                                ) + es);
                            },
                            None => {},
                        }
                    }
                    entries.push((key_bytes, v));
                    prev = Some((kstart, kend));
                    proof {
                        prev_key = Some(key);
                    }
                    pos = r;
                },
            }
            k = k + 1;
        }
        assert(view_entries(entries@) + Seq::<(Seq<u8>, SValue)>::empty() =~= view_entries(
            entries@,
        ));
        return Some((Value::Map(entries), pos));
    }
    if m == 6 && n == LINK_TAG {
        let (bm, bn, bq) = match read_head_exec(input, q) {
            None => return None,
            Some(h) => h,
        };
        if bm != 2 || bn != LINK_LEN as u64 || bn > (input.len() - bq) as u64 {
            return None;
        }
        let end = bq + LINK_LEN;
        if input[bq] != 0x00 || input[bq + 1] != 0x01 || input[bq + 2] != 0x71 || input[bq + 3]
            != 0x12 || input[bq + 4] != 0x20 {
            proof {
                let b = s.subrange(bq as int, end as int);
                assert(b[0] == input[bq as int] && b[1] == input[bq + 1] && b[2] == input[bq + 2]
                    && b[3] == input[bq + 3] && b[4] == input[bq + 4]);
                assert(b.subrange(0, 5)[0] == b[0]);
                assert(b.subrange(0, 5)[1] == b[1]);
                assert(b.subrange(0, 5)[2] == b[2]);
                assert(b.subrange(0, 5)[3] == b[3]);
                assert(b.subrange(0, 5)[4] == b[4]);
                assert(!link_bytes(b));
            }
            return None;
        }
        let bytes = copy_range(input, bq, end);
        proof {
            let b = s.subrange(bq as int, end as int);
            assert(b.subrange(0, 5) =~= link_prefix());
        }
        return Some((Value::Link(bytes), end));
    }
    None
}

} // verus!
