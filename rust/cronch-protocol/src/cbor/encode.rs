//! The encoder, proved to write the specification's `enc`.

#[cfg(verus_only)]
use super::lemmas::*;
#[cfg(verus_only)]
use super::spec::*;
use super::spec::LINK_TAG;
use super::value::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

fn push_all(out: &mut Vec<u8>, src: &[u8])
    ensures
        final(out)@ == old(out)@ + src@,
{
    let mut i: usize = 0;
    while i < src.len()
        invariant
            i <= src.len(),
            out@ == old(out)@ + src@.subrange(0, i as int),
        decreases src.len() - i,
    {
        out.push(src[i]);
        i = i + 1;
        assert(out@ =~= old(out)@ + src@.subrange(0, i as int));
    }
    assert(src@.subrange(0, src.len() as int) =~= src@);
}

/// Writes `n` as `w` big-endian bytes.
fn push_be(out: &mut Vec<u8>, n: u64, w: usize)
    ensures
        final(out)@ == old(out)@ + be(n as nat, w as nat),
{
    // Collects the bytes back to front, as `be` defines them.
    let mut bytes: Vec<u8> = Vec::new();
    let mut x = n;
    let mut i: usize = 0;
    assert(be(n as nat, w as nat) =~= be(x as nat, (w - i) as nat) + bytes@);
    while i < w
        invariant
            i <= w,
            be(n as nat, w as nat) == be(x as nat, (w - i) as nat) + bytes@,
        decreases w - i,
    {
        let ghost before = bytes@;
        let ghost x0 = x as nat;
        let ghost r = (w - i) as nat;
        bytes.insert(0, (x % 256) as u8);
        x = x / 256;
        i = i + 1;
        assert(be(x0, r) == be(x0 / 256, (r - 1) as nat).push((x0 % 256) as u8));
        assert(be(x0, r) + before =~= be(x as nat, (w - i) as nat) + bytes@);
    }
    assert(be(x as nat, 0) =~= Seq::<u8>::empty());
    assert(be(n as nat, w as nat) =~= bytes@);
    push_all(out, bytes.as_slice());
}

fn push_head(out: &mut Vec<u8>, major: u8, n: u64)
    requires
        major < 8,
    ensures
        final(out)@ == old(out)@ + head(major, n as nat),
{
    let (info, w): (u8, usize) = if n < 24 {
        (n as u8, 0)
    } else if n < 0x100 {
        (24, 1)
    } else if n < 0x1_0000 {
        (25, 2)
    } else if n < 0x1_0000_0000 {
        (26, 4)
    } else {
        (27, 8)
    };
    out.push(major * 32 + info);
    push_be(out, n, w);
    assert(out@ =~= old(out)@ + head(major, n as nat));
}

fn push_link(out: &mut Vec<u8>, b: &[u8])
    ensures
        final(out)@ == old(out)@ + enc(SValue::Link(b@)),
{
    push_head(out, 6, LINK_TAG);
    push_head(out, 2, b.len() as u64);
    push_all(out, b);
    assert(out@ =~= old(out)@ + enc(SValue::Link(b@)));
}

/// Appends a value's encoding to `out`.
#[verifier::loop_isolation(false)]
pub fn encode_into(v: &Value, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc(view_value(*v)),
    decreases v,
{
    match v {
        Value::Uint(n) => push_head(out, 0, *n),
        Value::Bytes(b) => {
            push_head(out, 2, b.len() as u64);
            push_all(out, b.as_slice());
            assert(out@ =~= old(out)@ + enc(view_value(*v)));
        },
        Value::Link(b) => push_link(out, b.as_slice()),
        Value::Text(t) => {
            push_head(out, 3, t.len() as u64);
            push_all(out, t.as_slice());
            assert(out@ =~= old(out)@ + enc(view_value(*v)));
        },
        Value::Array(xs) => {
            proof {
                lemma_view_items_index(xs@);
            }
            push_head(out, 4, xs.len() as u64);
            let ghost start = out@;
            let ghost vs = view_items(xs@);
            let mut i: usize = 0;
            assert(vs.take(0) =~= Seq::<SValue>::empty());
            while i < xs.len()
                invariant
                    i <= xs.len(),
                    vs == view_items(xs@),
                    vs.len() == xs.len(),
                    forall|j: int| 0 <= j < xs.len() ==> #[trigger] vs[j] == view_value(xs@[j]),
                    out@ == start + enc_items(vs.take(i as int)),
                decreases xs.len() - i,
            {
                let ghost before = out@;
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*xs, i as int);
                    assert(*xs == v->Array_0);
                    assert(decreases_to!(*v => *xs));
                    assert(decreases_to!(*xs => xs[i as int]));
                    assert(decreases_to!(*v => xs[i as int]));
                }
                encode_into(&xs[i], out);
                proof {
                    assert(vs.take(i + 1) =~= vs.take(i as int).push(vs[i as int]));
                    lemma_enc_items_push(vs.take(i as int), vs[i as int]);
                    assert(out@ =~= start + enc_items(vs.take(i + 1)));
                }
                i = i + 1;
            }
            assert(vs.take(xs.len() as int) =~= vs);
            assert(out@ =~= old(out)@ + enc(view_value(*v)));
        },
        Value::Map(es) => {
            proof {
                lemma_view_entries_index(es@);
            }
            push_head(out, 5, es.len() as u64);
            let ghost start = out@;
            let ghost vs = view_entries(es@);
            let mut i: usize = 0;
            assert(vs.take(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
            while i < es.len()
                invariant
                    i <= es.len(),
                    vs == view_entries(es@),
                    vs.len() == es.len(),
                    forall|j: int|
                        0 <= j < es.len() ==> #[trigger] vs[j] == (
                            es@[j].0@,
                            view_value(es@[j].1),
                        ),
                    out@ == start + enc_entries(vs.take(i as int)),
                decreases es.len() - i,
            {
                let ghost before = out@;
                let (key, value) = &es[i];
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*es, i as int);
                    assert(*es == v->Map_0);
                    assert(decreases_to!(*v => *es));
                    assert(decreases_to!(*es => es[i as int]));
                    assert(decreases_to!(es[i as int] => es[i as int].1));
                    assert(decreases_to!(*v => es[i as int].1));
                }
                push_head(out, 3, key.len() as u64);
                push_all(out, key.as_slice());
                encode_into(value, out);
                proof {
                    assert(vs.take(i + 1) =~= vs.take(i as int).push(vs[i as int]));
                    lemma_enc_entries_push(vs.take(i as int), vs[i as int]);
                    assert(out@ =~= start + enc_entries(vs.take(i + 1)));
                }
                i = i + 1;
            }
            assert(vs.take(es.len() as int) =~= vs);
            assert(out@ =~= old(out)@ + enc(view_value(*v)));
        },
    }
}

} // verus!
