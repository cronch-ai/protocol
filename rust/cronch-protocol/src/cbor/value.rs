//! The executable value, and its view as a specification value.

#[cfg(verus_only)]
use super::spec::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// A value of the protocol's CBOR profile. Text strings and map keys are held as their UTF-8
/// bytes: a decoded value's are always valid UTF-8, and `encode` does not check them.
#[derive(Debug, PartialEq, Eq)]
pub enum Value {
    Uint(u64),
    Bytes(Vec<u8>),
    Text(Vec<u8>),
    Array(Vec<Value>),
    Map(Vec<(Vec<u8>, Value)>),
    /// A link: tag 42 around a byte string of `LINK_LEN` bytes that begins with the link
    /// prefix, held as that byte string.
    Link(Vec<u8>),
}

pub open spec fn view_value(v: Value) -> SValue
    decreases v,
{
    match v {
        Value::Uint(n) => SValue::Uint(n as nat),
        Value::Bytes(b) => SValue::Bytes(b@),
        Value::Text(t) => SValue::Text(t@),
        Value::Array(xs) => SValue::Array(view_items(xs@)),
        Value::Map(es) => SValue::Map(view_entries(es@)),
        Value::Link(b) => SValue::Link(b@),
    }
}

pub open spec fn view_items(xs: Seq<Value>) -> Seq<SValue>
    decreases xs,
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        view_items(xs.drop_last()).push(view_value(xs.last()))
    }
}

pub open spec fn view_entries(es: Seq<(Vec<u8>, Value)>) -> Seq<(Seq<u8>, SValue)>
    decreases es,
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        view_entries(es.drop_last()).push((es.last().0@, view_value(es.last().1)))
    }
}

pub proof fn lemma_view_items_push(xs: Seq<Value>, x: Value)
    ensures
        view_items(xs.push(x)) == view_items(xs).push(view_value(x)),
{
    assert(xs.push(x).drop_last() =~= xs);
}

pub proof fn lemma_view_entries_push(es: Seq<(Vec<u8>, Value)>, e: (Vec<u8>, Value))
    ensures
        view_entries(es.push(e)) == view_entries(es).push((e.0@, view_value(e.1))),
{
    assert(es.push(e).drop_last() =~= es);
}

pub proof fn lemma_view_items_index(xs: Seq<Value>)
    ensures
        view_items(xs).len() == xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] view_items(xs)[i] == view_value(xs[i]),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_view_items_index(xs.drop_last());
    }
}

pub proof fn lemma_view_entries_index(es: Seq<(Vec<u8>, Value)>)
    ensures
        view_entries(es).len() == es.len(),
        forall|i: int|
            0 <= i < es.len() ==> #[trigger] view_entries(es)[i] == (es[i].0@, view_value(es[i].1)),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_view_entries_index(es.drop_last());
    }
}

} // verus!

impl Clone for Value {
    fn clone(&self) -> Value {
        crate::wire::clone_value(self)
    }
}
