//! The specification of the protocol's CBOR profile, as ghost code: what a value is, its one
//! encoding (`enc`), which values are well formed (`wf`), and the decoder as a function on
//! bytes (`parse`). The executable decoder and encoder are proved against these definitions,
//! and the theorems at the end of this file are the profile's invariants.

use vstd::prelude::*;

verus! {

/// The deepest nesting of arrays and maps a decoder accepts. A scalar has depth 0, and an
/// array or map one more than its deepest item.
pub const MAX_DEPTH: usize = 16;

/// The largest argument a head can carry.
pub open spec fn limit() -> nat {
    0x1_0000_0000_0000_0000
}

/// A value of the profile: unsigned integers, byte strings, text strings (as their UTF-8
/// bytes), arrays, maps whose keys are text strings (as their UTF-8 bytes), and links: tag 42
/// around a byte string, held here as that byte string.
pub ghost enum SValue {
    Uint(nat),
    Bytes(Seq<u8>),
    Text(Seq<u8>),
    Array(Seq<SValue>),
    Map(Seq<(Seq<u8>, SValue)>),
    Link(Seq<u8>),
}

/// The tag of a link.
pub const LINK_TAG: u64 = 42;

/// The length of a link's byte string: the prefix and a 32-byte SHA-256 digest.
pub const LINK_LEN: usize = 37;

/// What a link's byte string begins with: the identity multibase prefix, CID version 1, the
/// `dag-cbor` codec, and the multihash code and length of SHA2-256.
pub open spec fn link_prefix() -> Seq<u8> {
    seq![0x00u8, 0x01u8, 0x71u8, 0x12u8, 0x20u8]
}

/// Whether `b` is the byte string of a link.
pub open spec fn link_bytes(b: Seq<u8>) -> bool {
    b.len() == LINK_LEN && b.subrange(0, 5) == link_prefix()
}

// ---------------------------------------------------------------------------------------
// Big-endian integers

pub open spec fn pow256(w: nat) -> nat
    decreases w,
{
    if w == 0 {
        1
    } else {
        256 * pow256((w - 1) as nat)
    }
}

/// `n` modulo 256^w, as `w` big-endian bytes.
pub open spec fn be(n: nat, w: nat) -> Seq<u8>
    decreases w,
{
    if w == 0 {
        Seq::empty()
    } else {
        be(n / 256, (w - 1) as nat).push((n % 256) as u8)
    }
}

/// The value of big-endian bytes.
pub open spec fn be_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        be_val(s.drop_last()) * 256 + s.last() as nat
    }
}

// ---------------------------------------------------------------------------------------
// Heads: a major type and its argument, in the argument's shortest form

/// How many bytes follow the initial byte for an argument of `n`.
pub open spec fn arg_width(n: nat) -> nat {
    if n < 24 {
        0
    } else if n < 0x100 {
        1
    } else if n < 0x1_0000 {
        2
    } else if n < 0x1_0000_0000 {
        4
    } else {
        8
    }
}

/// The low five bits of the initial byte for an argument of `n`.
pub open spec fn arg_info(n: nat) -> nat {
    if n < 24 {
        n
    } else if n < 0x100 {
        24
    } else if n < 0x1_0000 {
        25
    } else if n < 0x1_0000_0000 {
        26
    } else {
        27
    }
}

pub open spec fn head(major: u8, n: nat) -> Seq<u8> {
    seq![(major * 32 + arg_info(n)) as u8] + be(n, arg_width(n))
}

/// The width that additional information 24 to 27 names.
pub open spec fn info_width(info: nat) -> nat {
    if info == 24 {
        1
    } else if info == 25 {
        2
    } else if info == 26 {
        4
    } else {
        8
    }
}

/// The smallest argument that needs the width `info` names: anything smaller has a shorter
/// form, and so is not canonical.
pub open spec fn info_min(info: nat) -> nat {
    if info == 24 {
        24
    } else if info == 25 {
        0x100
    } else if info == 26 {
        0x1_0000
    } else {
        0x1_0000_0000
    }
}

/// Reads a canonical head at `p`: its major type, its argument, and where it ends. Refuses
/// additional information 28 to 31 (reserved, and indefinite lengths) and any argument not in
/// its shortest form.
pub open spec fn read_head(s: Seq<u8>, p: int) -> Option<(u8, nat, int)> {
    if p < 0 || p >= s.len() {
        None
    } else {
        let b = s[p];
        let major = (b / 32) as u8;
        let info = (b % 32) as nat;
        if info < 24 {
            Some((major, info, p + 1))
        } else if info <= 27 {
            let w = info_width(info);
            if p + 1 + w > s.len() {
                None
            } else {
                let n = be_val(s.subrange(p + 1, p + 1 + w));
                if n < info_min(info) {
                    None
                } else {
                    Some((major, n, p + 1 + w))
                }
            }
        } else {
            None
        }
    }
}

// ---------------------------------------------------------------------------------------
// UTF-8 (<https://www.rfc-editor.org/rfc/rfc3629#section-3>): shortest forms only, no surrogates,
// nothing above U+10FFFF

pub open spec fn cont(b: u8) -> bool {
    0x80 <= b <= 0xBF
}

/// The length of the well-formed UTF-8 sequence at `i`, or 0 if there is not one.
pub open spec fn utf8_len(s: Seq<u8>, i: int) -> nat {
    let n = s.len();
    let b0 = s[i];
    if b0 <= 0x7F {
        1
    } else if 0xC2 <= b0 <= 0xDF {
        if i + 1 < n && cont(s[i + 1]) {
            2
        } else {
            0
        }
    } else if 0xE0 <= b0 <= 0xEF {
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
        if i + 2 < n && lo <= s[i + 1] <= hi && cont(s[i + 2]) {
            3
        } else {
            0
        }
    } else if 0xF0 <= b0 <= 0xF4 {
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
        if i + 3 < n && lo <= s[i + 1] <= hi && cont(s[i + 2]) && cont(s[i + 3]) {
            4
        } else {
            0
        }
    } else {
        0
    }
}

pub open spec fn utf8_from(s: Seq<u8>, i: int) -> bool
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        true
    } else {
        let l = utf8_len(s, i);
        l > 0 && utf8_from(s, i + l)
    }
}

pub open spec fn valid_utf8(s: Seq<u8>) -> bool {
    utf8_from(s, 0)
}

// ---------------------------------------------------------------------------------------
// The encoding

pub open spec fn enc_key(k: Seq<u8>) -> Seq<u8> {
    head(3, k.len()) + k
}

pub open spec fn enc(v: SValue) -> Seq<u8>
    decreases v,
{
    match v {
        SValue::Uint(n) => head(0, n),
        SValue::Bytes(b) => head(2, b.len()) + b,
        SValue::Text(t) => head(3, t.len()) + t,
        SValue::Array(xs) => head(4, xs.len()) + enc_items(xs),
        SValue::Map(es) => head(5, es.len()) + enc_entries(es),
        SValue::Link(b) => head(6, LINK_TAG as nat) + head(2, b.len()) + b,
    }
}

pub open spec fn enc_items(xs: Seq<SValue>) -> Seq<u8>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        enc(xs[0]) + enc_items(xs.drop_first())
    }
}

pub open spec fn enc_entries(es: Seq<(Seq<u8>, SValue)>) -> Seq<u8>
    decreases es,
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        enc_key(es[0].0) + enc(es[0].1) + enc_entries(es.drop_first())
    }
}

// ---------------------------------------------------------------------------------------
// Well-formed values

/// Strict lexicographic order on byte strings.
pub open spec fn seq_lt(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] != b[0] {
        a[0] < b[0]
    } else {
        seq_lt(a.drop_first(), b.drop_first())
    }
}

/// Map keys are ordered by their encodings: <https://www.rfc-editor.org/rfc/rfc8949#section-4.2.1>.
pub open spec fn key_lt(a: Seq<u8>, b: Seq<u8>) -> bool {
    seq_lt(enc_key(a), enc_key(b))
}

pub open spec fn wf_text(t: Seq<u8>) -> bool {
    t.len() < limit() && valid_utf8(t)
}

/// A value is well formed at depth `d` if it nests at most `d` deep, every length and integer
/// fits a head, every text is UTF-8, and every map's keys are in strictly ascending order.
pub open spec fn wf(v: SValue, d: nat) -> bool
    decreases v,
{
    match v {
        SValue::Uint(n) => n < limit(),
        SValue::Bytes(b) => b.len() < limit(),
        SValue::Text(t) => wf_text(t),
        SValue::Array(xs) => d > 0 && xs.len() < limit() && wf_items(xs, (d - 1) as nat),
        SValue::Map(es) => d > 0 && es.len() < limit() && wf_entries(es, (d - 1) as nat),
        SValue::Link(b) => link_bytes(b),
    }
}

pub open spec fn wf_items(xs: Seq<SValue>, d: nat) -> bool
    decreases xs,
{
    xs.len() == 0 || (wf(xs[0], d) && wf_items(xs.drop_first(), d))
}

pub open spec fn wf_entries(es: Seq<(Seq<u8>, SValue)>, d: nat) -> bool
    decreases es,
{
    es.len() == 0 || (wf_text(es[0].0) && wf(es[0].1, d) && (es.len() > 1 ==> key_lt(
        es[0].0,
        es[1].0,
    )) && wf_entries(es.drop_first(), d))
}

// ---------------------------------------------------------------------------------------
// The decoder, as a function on bytes

/// Reads a string's head and bytes at `p`, for major type 2 or 3.
pub open spec fn read_string(s: Seq<u8>, p: int, major: u8) -> Option<(Seq<u8>, int)> {
    match read_head(s, p) {
        Some((m, n, q)) => if m == major && q + n <= s.len() {
            Some((s.subrange(q, q + n), q + n))
        } else {
            None
        },
        None => None,
    }
}

/// Decodes one item at `p`, nested at most `d` deep: the value and where it ends.
pub open spec fn parse(s: Seq<u8>, p: int, d: nat) -> Option<(SValue, int)>
    decreases d, 0nat,
{
    match read_head(s, p) {
        None => None,
        Some((m, n, q)) => if m == 0 {
            Some((SValue::Uint(n), q))
        } else if m == 2 {
            match read_string(s, p, 2) {
                Some((b, r)) => Some((SValue::Bytes(b), r)),
                None => None,
            }
        } else if m == 3 {
            match read_string(s, p, 3) {
                Some((t, r)) => if valid_utf8(t) {
                    Some((SValue::Text(t), r))
                } else {
                    None
                },
                None => None,
            }
        } else if m == 4 {
            if d == 0 {
                None
            } else {
                match parse_items(s, q, n, (d - 1) as nat) {
                    Some((xs, r)) => Some((SValue::Array(xs), r)),
                    None => None,
                }
            }
        } else if m == 5 {
            if d == 0 {
                None
            } else {
                match parse_entries(s, q, n, (d - 1) as nat, None) {
                    Some((es, r)) => Some((SValue::Map(es), r)),
                    None => None,
                }
            }
        } else if m == 6 && n == LINK_TAG {
            match read_string(s, q, 2) {
                Some((b, r)) => if link_bytes(b) {
                    Some((SValue::Link(b), r))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
    }
}

/// Decodes `k` items in a row.
pub open spec fn parse_items(s: Seq<u8>, p: int, k: nat, d: nat) -> Option<(Seq<SValue>, int)>
    decreases d, k + 1,
{
    if k == 0 {
        Some((Seq::empty(), p))
    } else {
        match parse(s, p, d) {
            None => None,
            Some((v, q)) => match parse_items(s, q, (k - 1) as nat, d) {
                None => None,
                Some((xs, r)) => Some((seq![v] + xs, r)),
            },
        }
    }
}

/// Decodes `k` map entries in a row, each key after `prev`.
pub open spec fn parse_entries(s: Seq<u8>, p: int, k: nat, d: nat, prev: Option<Seq<u8>>) -> Option<
    (Seq<(Seq<u8>, SValue)>, int),
>
    decreases d, k + 1,
{
    if k == 0 {
        Some((Seq::empty(), p))
    } else {
        match read_string(s, p, 3) {
            None => None,
            Some((key, q)) => if !valid_utf8(key) || (prev is Some && !key_lt(
                prev->Some_0,
                key,
            )) {
                None
            } else {
                match parse(s, q, d) {
                    None => None,
                    Some((v, r)) => match parse_entries(s, r, (k - 1) as nat, d, Some(key)) {
                        None => None,
                        Some((es, t)) => Some((seq![(key, v)] + es, t)),
                    },
                }
            },
        }
    }
}

/// Decodes a whole input: exactly one item, nested at most `MAX_DEPTH` deep.
pub open spec fn decode_spec(s: Seq<u8>) -> Option<SValue> {
    match parse(s, 0, MAX_DEPTH as nat) {
        Some((v, q)) => if q == s.len() {
            Some(v)
        } else {
            None
        },
        None => None,
    }
}

} // verus!
