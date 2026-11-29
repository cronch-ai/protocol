//! Objects: goals, constructions and definitions, identified by their content hashes.
//!
//! Verified for `Goal`, `Construction`, `Definition` and `Object`, with each object compared by
//! its view (`SGoal` and so on):
//!
//! - `decode` never panics. If it returns an object, the bytes are that object's encoding and the
//!   object is well formed.
//! - `decode` returns every well-formed object from its encoding. With the above,
//!   `decode(encode(o))` is `o` for every well-formed `o`, and `encode(decode(b))` is `b` for every
//!   `b` that `decode` accepts.
//! - `header` is the encoding of a well-formed CBOR value whenever the object is well formed, and
//!   `content_hash` is the SHA-256 digest of `header`.
//! - Distinct well-formed objects have distinct headers and distinct content hashes, unless
//!   SHA-256 has a collision (`theorem_header_injective`, `theorem_content_hash_injective`).
//!
//! An object is well formed if its `spec_lang` is not empty, each hole is a well-formed goal
//! under its own content hash, and no length reaches 2^64.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::redundant_as_str,
    clippy::vec_init_then_push,
    clippy::while_let_loop
)]

#[cfg(verus_only)]
use crate::cbor::spec::*;
use crate::cbor::{self, Value};
#[cfg(verus_only)]
use crate::cbor::{lemmas::lemma_seq_lt_irreflexive, theorems::theorem_injective, value::*};
use crate::error::Error;
#[cfg(verus_only)]
use crate::hash::multihash;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::lemmas::*;
#[cfg(verus_only)]
use crate::trusted::spec_sha256;
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, first, hash_set_sv, hash_sv, lemma_entries_determined, lemma_entry_lt_strict,
    lemma_hash_set_sv_injective, lemma_hash_set_wf, lemma_hash_sv_injective, lemma_short_key_lt,
    lemma_text_sv_injective, lemma_wf_entries_sorted, text_sv, utf8,
};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::{cmp::OrdSpec, iter::IteratorSpec};
#[cfg(verus_only)]
use vstd::string::is_ascii;
#[cfg(verus_only)]
use vstd::utf8::encode_utf8;

verus! {

broadcast use {
    crate::hash::lemma_hash_obeys_cmp,
    crate::hash::lemma_hash_view_injective,
    crate::hash::lemma_hash_len,
};

/// What must be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Goal {
    /// The language and version the goal is written in, such as `lean4@4.35.0`.
    pub spec_lang: String,
    /// The specification, in the language's encoding.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub spec: Vec<u8>,
    /// The definitions and constructions the specification depends on.
    pub context: BTreeSet<Hash>,
}

/// A proposed solution to a goal, possibly partial.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Construction {
    /// The content hash of the goal this claims to satisfy.
    pub goal: Hash,
    /// The proposed term, in the goal's language's encoding.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub term: Vec<u8>,
    /// The obligations left open, which the term refers to by content hash. Empty means
    /// complete.
    pub holes: Holes,
    /// The constructions this one uses.
    pub deps: BTreeSet<Hash>,
}

/// A construction's holes: goals, each identified by its content hash. Kept in ascending order of
/// content hash, so that a construction has one encoding however its holes were collected.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(type = "({ type: \"goal\" } & Goal)[]"))]
pub struct Holes(BTreeMap<Hash, Goal>);

/// Anything a goal can refer to without asking for it to be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Definition {
    pub spec_lang: String,
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub body: Vec<u8>,
    pub context: BTreeSet<Hash>,
}

/// Any of the three objects: what `fetch` returns, or a message can carry unasked.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(tag = "type", rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(rename = "CronchObject"))]
pub enum Object {
    Goal(Goal),
    Construction(Construction),
    Definition(Definition),
}

pub(crate) fn entry(key: &str, value: Value) -> (r: (Vec<u8>, Value))
    ensures
        r.0@ == utf8(key),
        r.1 == value,
{
    (wire::copy(key.as_bytes()), value)
}

/// A goal as a value.
pub struct SGoal {
    pub spec_lang: Seq<char>,
    pub spec: Seq<u8>,
    pub context: Set<Hash>,
}

/// A definition as a value.
pub struct SDefinition {
    pub spec_lang: Seq<char>,
    pub body: Seq<u8>,
    pub context: Set<Hash>,
}

/// A construction as a value.
pub struct SConstruction {
    pub goal: Hash,
    pub term: Seq<u8>,
    pub holes: Map<Hash, SGoal>,
    pub deps: Set<Hash>,
}

impl View for Holes {
    type V = Map<Hash, SGoal>;

    closed spec fn view(&self) -> Map<Hash, SGoal> {
        self.0@.map_values(|g: Goal| g@)
    }
}

impl View for Construction {
    type V = SConstruction;

    open spec fn view(&self) -> SConstruction {
        SConstruction { goal: self.goal, term: self.term@, holes: self.holes@, deps: self.deps@ }
    }
}

/// An object as a value.
pub enum SObject {
    Goal(SGoal),
    Construction(SConstruction),
    Definition(SDefinition),
}

impl View for Object {
    type V = SObject;

    open spec fn view(&self) -> SObject {
        match self {
            Object::Goal(g) => SObject::Goal(g@),
            Object::Construction(c) => SObject::Construction(c@),
            Object::Definition(d) => SObject::Definition(d@),
        }
    }
}

impl View for Goal {
    type V = SGoal;

    open spec fn view(&self) -> SGoal {
        SGoal { spec_lang: self.spec_lang@, spec: self.spec@, context: self.context@ }
    }
}

impl View for Definition {
    type V = SDefinition;

    open spec fn view(&self) -> SDefinition {
        SDefinition { spec_lang: self.spec_lang@, body: self.body@, context: self.context@ }
    }
}

/// The entries of a goal, a definition, or the header of either, which differ in the first.
pub open spec fn object_entries(
    first: (Seq<u8>, SValue),
    kind: Seq<char>,
    context: Set<Hash>,
    spec_lang: Seq<char>,
) -> Seq<(Seq<u8>, SValue)> {
    seq![
        first,
        (utf8("type"), text_sv(kind)),
        (utf8("context"), hash_set_sv(context)),
        (utf8("spec_lang"), text_sv(spec_lang)),
    ]
}

pub open spec fn goal_entries(g: SGoal) -> Seq<(Seq<u8>, SValue)> {
    object_entries((utf8("spec"), SValue::Bytes(g.spec)), "goal"@, g.context, g.spec_lang)
}

pub open spec fn definition_entries(d: SDefinition) -> Seq<(Seq<u8>, SValue)> {
    object_entries((utf8("body"), SValue::Bytes(d.body)), "definition"@, d.context, d.spec_lang)
}

pub open spec fn goal_header_entries(g: SGoal) -> Seq<(Seq<u8>, SValue)> {
    object_entries(
        (utf8("spec"), SValue::Bytes(multihash(spec_sha256(g.spec)@))),
        "goal"@,
        g.context,
        g.spec_lang,
    )
}

pub open spec fn definition_header_entries(d: SDefinition) -> Seq<(Seq<u8>, SValue)> {
    object_entries(
        (utf8("body"), SValue::Bytes(multihash(spec_sha256(d.body)@))),
        "definition"@,
        d.context,
        d.spec_lang,
    )
}

/// The digest of a goal's content hash.
pub open spec fn goal_hash(g: SGoal) -> Seq<u8> {
    spec_sha256(enc(SValue::Map(goal_header_entries(g))))@
}

pub open spec fn definition_hash(d: SDefinition) -> Seq<u8> {
    spec_sha256(enc(SValue::Map(definition_header_entries(d))))@
}

/// Holes as a value: their goals, in ascending order of content hash.
pub open spec fn holes_sv(m: Map<Hash, SGoal>) -> SValue {
    SValue::Array(listing(m.dom()).map_values(|h: Hash| goal_sv(m[h])))
}

pub open spec fn construction_entries(c: SConstruction) -> Seq<(Seq<u8>, SValue)> {
    seq![
        (utf8("deps"), hash_set_sv(c.deps)),
        (utf8("goal"), hash_sv(c.goal)),
        (utf8("term"), SValue::Bytes(c.term)),
        (utf8("type"), text_sv("construction"@)),
        (utf8("holes"), holes_sv(c.holes)),
    ]
}

pub open spec fn construction_header_entries(c: SConstruction) -> Seq<(Seq<u8>, SValue)> {
    seq![
        (utf8("deps"), hash_set_sv(c.deps)),
        (utf8("goal"), hash_sv(c.goal)),
        (utf8("term"), SValue::Bytes(multihash(spec_sha256(c.term)@))),
        (utf8("type"), text_sv("construction"@)),
        (utf8("holes"), hash_set_sv(c.holes.dom())),
    ]
}

pub open spec fn construction_sv(c: SConstruction) -> SValue {
    SValue::Map(construction_entries(c))
}

pub open spec fn construction_hash(c: SConstruction) -> Seq<u8> {
    spec_sha256(enc(SValue::Map(construction_header_entries(c))))@
}

/// Each hole is a well-formed goal, under its content hash.
pub open spec fn wf_holes(m: Map<Hash, SGoal>) -> bool {
    &&& m.dom().len() < limit()
    &&& forall|h: Hash| #[trigger] m.contains_key(h) ==> wf_goal(m[h]) && h@ == goal_hash(m[h])
}

pub open spec fn wf_construction(c: SConstruction) -> bool {
    &&& c.term.len() < limit()
    &&& c.deps.len() < limit()
    &&& wf_holes(c.holes)
}

pub open spec fn entries_of(o: SObject) -> Seq<(Seq<u8>, SValue)> {
    match o {
        SObject::Goal(g) => goal_entries(g),
        SObject::Construction(c) => construction_entries(c),
        SObject::Definition(d) => definition_entries(d),
    }
}

pub open spec fn header_entries_of(o: SObject) -> Seq<(Seq<u8>, SValue)> {
    match o {
        SObject::Goal(g) => goal_header_entries(g),
        SObject::Construction(c) => construction_header_entries(c),
        SObject::Definition(d) => definition_header_entries(d),
    }
}

pub open spec fn object_sv(o: SObject) -> SValue {
    SValue::Map(entries_of(o))
}

pub open spec fn wf_object(o: SObject) -> bool {
    match o {
        SObject::Goal(g) => wf_goal(g),
        SObject::Construction(c) => wf_construction(c),
        SObject::Definition(d) => wf_definition(d),
    }
}

pub open spec fn kind_of(o: SObject) -> Seq<char> {
    match o {
        SObject::Goal(_) => "goal"@,
        SObject::Construction(_) => "construction"@,
        SObject::Definition(_) => "definition"@,
    }
}

/// Where `"type"` is among an object's entries.
pub open spec fn type_index(o: SObject) -> int {
    match o {
        SObject::Construction(_) => 3,
        _ => 1,
    }
}

pub open spec fn goal_sv(g: SGoal) -> SValue {
    SValue::Map(goal_entries(g))
}

pub open spec fn definition_sv(d: SDefinition) -> SValue {
    SValue::Map(definition_entries(d))
}


/// A `spec_lang` is not empty, and no length reaches 2^64.
pub open spec fn wf_fields(spec_lang: Seq<char>, bytes: Seq<u8>, context: Set<Hash>) -> bool {
    &&& spec_lang.len() > 0
    &&& encode_utf8(spec_lang).len() < limit()
    &&& bytes.len() < limit()
    &&& context.len() < limit()
}

pub open spec fn wf_goal(g: SGoal) -> bool {
    wf_fields(g.spec_lang, g.spec, g.context)
}

pub open spec fn wf_definition(d: SDefinition) -> bool {
    wf_fields(d.spec_lang, d.body, d.context)
}

pub(crate) proof fn lemma_keys()
    ensures
        utf8("spec") == seq![115u8, 112, 101, 99],
        utf8("body") == seq![98u8, 111, 100, 121],
        utf8("type") == seq![116u8, 121, 112, 101],
        utf8("context") == seq![99u8, 111, 110, 116, 101, 120, 116],
        utf8("spec_lang") == seq![115u8, 112, 101, 99, 95, 108, 97, 110, 103],
        utf8("goal") == seq![103u8, 111, 97, 108],
        utf8("definition") == seq![100u8, 101, 102, 105, 110, 105, 116, 105, 111, 110],
        utf8("deps") == seq![100u8, 101, 112, 115],
        utf8("goal") == seq![103u8, 111, 97, 108],
        utf8("term") == seq![116u8, 101, 114, 109],
        utf8("holes") == seq![104u8, 111, 108, 101, 115],
        utf8("construction") == seq![99u8, 111, 110, 115, 116, 114, 117, 99, 116, 105, 111, 110],
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("spec");
    reveal_strlit("body");
    reveal_strlit("type");
    reveal_strlit("context");
    reveal_strlit("spec_lang");
    reveal_strlit("goal");
    reveal_strlit("definition");
    reveal_strlit("deps");
    reveal_strlit("term");
    reveal_strlit("holes");
    reveal_strlit("construction");
    assert(is_ascii("spec"));
    assert(is_ascii("body"));
    assert(is_ascii("type"));
    assert(is_ascii("context"));
    assert(is_ascii("spec_lang"));
    assert(is_ascii("goal"));
    assert(is_ascii("definition"));
    assert(is_ascii("deps"));
    assert(is_ascii("term"));
    assert(is_ascii("holes"));
    assert(is_ascii("construction"));
    assert(utf8("spec") =~= seq![115u8, 112, 101, 99]);
    assert(utf8("body") =~= seq![98u8, 111, 100, 121]);
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("context") =~= seq![99u8, 111, 110, 116, 101, 120, 116]);
    assert(utf8("spec_lang") =~= seq![115u8, 112, 101, 99, 95, 108, 97, 110, 103]);
    assert(utf8("goal") =~= seq![103u8, 111, 97, 108]);
    assert(utf8("definition") =~= seq![100u8, 101, 102, 105, 110, 105, 116, 105, 111, 110]);
    assert(utf8("deps") =~= seq![100u8, 101, 112, 115]);
    assert(utf8("term") =~= seq![116u8, 101, 114, 109]);
    assert(utf8("holes") =~= seq![104u8, 111, 108, 101, 115]);
    assert(utf8("construction") =~= seq![99u8, 111, 110, 115, 116, 114, 117, 99, 116, 105, 111, 110]);
}

proof fn lemma_object_entries_sorted(
    first: (Seq<u8>, SValue),
    kind: Seq<char>,
    context: Set<Hash>,
    spec_lang: Seq<char>,
)
    requires
        first.0 == utf8("spec") || first.0 == utf8("body"),
    ensures
        sorted_by(object_entries(first, kind, context, spec_lang), entry_lt()),
{
    lemma_keys();
    lemma_short_key_lt(first.0, utf8("type"));
    lemma_short_key_lt(utf8("type"), utf8("context"));
    lemma_short_key_lt(utf8("context"), utf8("spec_lang"));
    lemma_entry_lt_strict();
    let es = object_entries(first, kind, context, spec_lang);
    assert forall|i: int| 0 <= i < es.len() - 1 implies #[trigger] entry_lt()(es[i], es[i + 1]) by {
        if i == 0 {
        } else if i == 1 {
        } else {
        }
    }
    lemma_sorted_by_chain(es, entry_lt());
}

proof fn lemma_wf_entries_4(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        es.len() == 4,
    ensures
        wf_entries(es, d) == {
            &&& wf_text(es[0].0) && wf(es[0].1, d)
            &&& wf_text(es[1].0) && wf(es[1].1, d)
            &&& wf_text(es[2].0) && wf(es[2].1, d)
            &&& wf_text(es[3].0) && wf(es[3].1, d)
            &&& key_lt(es[0].0, es[1].0) && key_lt(es[1].0, es[2].0) && key_lt(es[2].0, es[3].0)
        },
{
    let e1 = es.drop_first();
    let e2 = e1.drop_first();
    let e3 = e2.drop_first();
    let e4 = e3.drop_first();
    assert(e1[0] == es[1] && e1[1] == es[2] && e2[0] == es[2] && e2[1] == es[3] && e3[0] == es[3]);
    assert(e4.len() == 0);
    assert(wf_entries(e4, d));
    assert(wf_entries(e3, d) == (wf_text(es[3].0) && wf(es[3].1, d)));
    assert(wf_entries(e2, d) == (wf_text(es[2].0) && wf(es[2].1, d) && key_lt(es[2].0, es[3].0)
        && wf_entries(e3, d)));
    assert(wf_entries(e1, d) == (wf_text(es[1].0) && wf(es[1].1, d) && key_lt(es[1].0, es[2].0)
        && wf_entries(e2, d)));
    assert(wf_entries(es, d) == (wf_text(es[0].0) && wf(es[0].1, d) && key_lt(es[0].0, es[1].0)
        && wf_entries(e1, d)));
}

/// The rest of a goal's or definition's entries, once `"type"` is taken.
pub(crate) proof fn lemma_object_rest(
    first_entry: (Seq<u8>, SValue),
    kind: Seq<char>,
    context: Set<Hash>,
    spec_lang: Seq<char>,
)
    requires
        first_entry.0 == utf8("spec") || first_entry.0 == utf8("body"),
    ensures
        ({
            let es = object_entries(first_entry, kind, context, spec_lang);
            let rest = es.remove(1);
            &&& rest == seq![es[0], es[2], es[3]]
            &&& first(rest, utf8("spec_lang"), 2)
            &&& seq![es[0], es[2]] == rest.remove(2)
            &&& first(seq![es[0], es[2]], first_entry.0, 0)
            &&& seq![es[2]] == seq![es[0], es[2]].remove(0)
            &&& first(seq![es[2]], utf8("context"), 0)
            &&& Seq::<(Seq<u8>, SValue)>::empty() == seq![es[2]].remove(0)
            &&& first(es, utf8("type"), 1)
        }),
{
    lemma_keys();
    let es = object_entries(first_entry, kind, context, spec_lang);
    assert(es.remove(1) =~= seq![es[0], es[2], es[3]]);
    assert(seq![es[0], es[2], es[3]].remove(2) =~= seq![es[0], es[2]]);
    assert(seq![es[0], es[2]].remove(0) =~= seq![es[2]]);
    assert(seq![es[2]].remove(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
    assert(first_entry.0.len() == 4);
    assert(first_entry.0[0] != 116u8);
    assert(first_entry.0 != utf8("type"));
    assert(first_entry.0 != utf8("spec_lang"));
    assert(utf8("context") != utf8("spec_lang"));
    assert(first(es, utf8("type"), 1));
    assert(first(es.remove(1), utf8("spec_lang"), 2));
    assert(first(seq![es[0], es[2]], first_entry.0, 0));
    assert(first(seq![es[2]], utf8("context"), 0));
}

pub(crate) proof fn lemma_object_wf(
    first: (Seq<u8>, SValue),
    kind: Seq<char>,
    context: Set<Hash>,
    spec_lang: Seq<char>,
    d: nat,
)
    requires
        d >= 2,
        first.0 == utf8("spec") || first.0 == utf8("body"),
        first.1 is Bytes,
        first.1->Bytes_0.len() < limit(),
        kind == "goal"@ || kind == "definition"@,
        encode_utf8(spec_lang).len() < limit(),
        context.len() < limit(),
    ensures
        wf(SValue::Map(object_entries(first, kind, context, spec_lang)), d),
{
    lemma_keys();
    lemma_encode_utf8_valid("spec"@);
    lemma_encode_utf8_valid("body"@);
    lemma_encode_utf8_valid("type"@);
    lemma_encode_utf8_valid("context"@);
    lemma_encode_utf8_valid("spec_lang"@);
    lemma_encode_utf8_valid(kind);
    lemma_encode_utf8_valid(spec_lang);
    assert(encode_utf8("goal"@) == utf8("goal"));
    assert(encode_utf8("definition"@) == utf8("definition"));
    lemma_hash_set_wf(context, (d - 1) as nat);
    lemma_short_key_lt(first.0, utf8("type"));
    lemma_short_key_lt(utf8("type"), utf8("context"));
    lemma_short_key_lt(utf8("context"), utf8("spec_lang"));
    let es = object_entries(first, kind, context, spec_lang);
    lemma_wf_entries_4(es, (d - 1) as nat);
    assert(wf_text(es[1].1->Text_0));
}

/// What a well-formed goal, definition or header says about its fields.
pub(crate) proof fn lemma_object_bounds(
    first: (Seq<u8>, SValue),
    kind: Seq<char>,
    context: Set<Hash>,
    spec_lang: Seq<char>,
    d: nat,
)
    requires
        wf(SValue::Map(object_entries(first, kind, context, spec_lang)), d),
    ensures
        sorted_by(object_entries(first, kind, context, spec_lang), entry_lt()),
        wf(first.1, (d - 1) as nat),
        encode_utf8(spec_lang).len() < limit(),
        context.len() < limit(),
{
    let es = object_entries(first, kind, context, spec_lang);
    lemma_wf_entries_sorted(es, (d - 1) as nat);
    lemma_wf_entries_4(es, (d - 1) as nat);
    assert(wf(es[2].1, (d - 1) as nat));
    assert(wf(es[3].1, (d - 1) as nat));
    lemma_listing_len(context);
}

pub(crate) proof fn lemma_object_entries_injective(
    a: (Seq<u8>, SValue),
    b: (Seq<u8>, SValue),
    kind: Seq<char>,
    ca: Set<Hash>,
    cb: Set<Hash>,
    sa: Seq<char>,
    sb: Seq<char>,
)
    requires
        object_entries(a, kind, ca, sa).remove(1) == object_entries(b, kind, cb, sb).remove(1),
    ensures
        a == b,
        ca == cb,
        sa == sb,
{
    let x = object_entries(a, kind, ca, sa).remove(1);
    let y = object_entries(b, kind, cb, sb).remove(1);
    assert(x[0] == y[0] && x[1] == y[1] && x[2] == y[2]);
    lemma_hash_set_sv_injective(ca, cb);
    lemma_text_sv_injective(sa, sb);
}

impl Goal {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(goal_sv(self@)),
    {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Goal, Error>)
        ensures
            r matches Ok(g) ==> wf_goal(g@) && bytes@ == enc(goal_sv(g@)),
            forall|g: SGoal|
                wf_goal(g) && bytes@ == #[trigger] enc(goal_sv(g)) ==> (r matches Ok(x) && x@ == g),
    {
        proof {
            assert forall|g: SGoal| wf_goal(g) implies wf(goal_sv(g), MAX_DEPTH as nat) by {
                lemma_object_wf(
                    (utf8("spec"), SValue::Bytes(g.spec)),
                    "goal"@,
                    g.context,
                    g.spec_lang,
                    MAX_DEPTH as nat,
                );
            }
        }
        let value = decode_value(bytes)?;
        proof {
            assert forall|g: SGoal| wf_goal(g) && bytes@ == #[trigger] enc(goal_sv(g)) implies view_value(
                value,
            ) == goal_sv(g) by {
                theorem_injective(view_value(value), goal_sv(g));
            }
        }
        Goal::from_value(value)
    }

    /// The encoding of the header, whose SHA-256 digest is the content hash.
    pub fn header(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(SValue::Map(goal_header_entries(self@))),
            wf_goal(self@) ==> wf(SValue::Map(goal_header_entries(self@)), MAX_DEPTH as nat),
    {
        proof {
            if wf_goal(self@) {
                lemma_object_wf(
                    (utf8("spec"), SValue::Bytes(multihash(spec_sha256(self@.spec)@))),
                    "goal"@,
                    self@.context,
                    self@.spec_lang,
                    MAX_DEPTH as nat,
                );
            }
        }
        cbor::encode(&self.header_value())
    }

    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h@ == goal_hash(self@),
    {
        Hash::of(self.header().as_slice())
    }

    /// The header's fields, in canonical key order.
    fn header_value(&self) -> (v: Value)
        ensures
            view_value(v) == SValue::Map(goal_header_entries(self@)),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("spec", wire::hash(&Hash::of(self.spec.as_slice()))));
        entries.push(entry("type", wire::text("goal")));
        entries.push(entry("context", wire::hash_set(&self.context)));
        entries.push(entry("spec_lang", wire::text(self.spec_lang.as_str())));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= goal_header_entries(self@));
        }
        Value::Map(entries)
    }

    /// The goal's fields, in canonical key order.
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == goal_sv(self@),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("spec", wire::bytes(self.spec.as_slice())));
        entries.push(entry("type", wire::text("goal")));
        entries.push(entry("context", wire::hash_set(&self.context)));
        entries.push(entry("spec_lang", wire::text(self.spec_lang.as_str())));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= goal_entries(self@));
        }
        Value::Map(entries)
    }

    pub(crate) fn from_value(value: Value) -> (r: Result<Goal, Error>)
        ensures
            r matches Ok(g) ==> {
                &&& g@.spec_lang.len() > 0
                &&& forall|d: nat| #[trigger]
                    wf(view_value(value), d) ==> wf_goal(g@) && view_value(value) == goal_sv(g@)
            },
            forall|g: SGoal|
                view_value(value) == #[trigger] goal_sv(g) && g.spec_lang.len() > 0 ==> (r matches Ok(
                    x,
                ) && x@ == g),
    {
        let ghost v = view_value(value);
        proof {
            lemma_keys();
            assert forall|g: SGoal| v == #[trigger] goal_sv(g) implies first(
                goal_entries(g),
                utf8("type"),
                1,
            ) by {
                lemma_object_rest((utf8("spec"), SValue::Bytes(g.spec)), "goal"@, g.context, g.spec_lang);
            }
        }
        let f = Fields::of(value, "goal")?;
        proof {
            assert forall|g: SGoal| v == #[trigger] goal_sv(g) implies f@ == goal_entries(g).remove(1) by {
                assert(first(goal_entries(g), utf8("type"), 1));
            }
        }
        let r = Goal::from_fields(f);
        proof {
            if r is Ok {
                let g = r->Ok_0;
                assert forall|d: nat| #[trigger] wf(v, d) implies wf_goal(g@) && v == goal_sv(g@) by {
                    lemma_wf_entries_sorted(f.orig@, (d - 1) as nat);
                    lemma_object_bounds(
                        (utf8("spec"), SValue::Bytes(g@.spec)),
                        "goal"@,
                        g@.context,
                        g@.spec_lang,
                        d,
                    );
                }
            }
        }
        r
    }

    fn from_fields(f: Fields) -> (r: Result<Goal, Error>)
        requires
            f.inv(),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("goal"@))),
        ensures
            r matches Ok(g) ==> {
                &&& g@.spec_lang.len() > 0
                &&& (sorted_by(f.orig@, entry_lt()) ==> f.orig@ == goal_entries(g@))
            },
            forall|g: SGoal|
                f@ == (#[trigger] goal_entries(g)).remove(1) && g.spec_lang.len() > 0 ==> (r matches Ok(
                    x,
                ) && x@ == g),
    {
        let (spec_lang, spec, context) = object_fields(f, "spec", Ghost("goal"@))?;
        Ok(Goal { spec_lang, spec, context })
    }
}

impl Construction {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(construction_sv(self@)),
    {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Construction, Error>)
        ensures
            r matches Ok(c) ==> wf_construction(c@) && bytes@ == enc(construction_sv(c@)),
            forall|c: SConstruction|
                wf_construction(c) && bytes@ == #[trigger] enc(construction_sv(c)) ==> (r matches Ok(x)
                    && x@ == c),
    {
        proof {
            assert forall|c: SConstruction| wf_construction(c) implies wf(
                construction_sv(c),
                MAX_DEPTH as nat,
            ) by {
                lemma_construction_wf(c, MAX_DEPTH as nat);
            }
        }
        let value = decode_value(bytes)?;
        proof {
            assert forall|c: SConstruction|
                wf_construction(c) && bytes@ == #[trigger] enc(construction_sv(c)) implies view_value(value)
                == construction_sv(c) by {
                theorem_injective(view_value(value), construction_sv(c));
            }
        }
        Construction::from_value(value)
    }

    /// The encoding of the header, whose SHA-256 digest is the content hash.
    pub fn header(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(SValue::Map(construction_header_entries(self@))),
            wf_construction(self@) ==> wf(
                SValue::Map(construction_header_entries(self@)),
                MAX_DEPTH as nat,
            ),
    {
        proof {
            if wf_construction(self@) {
                lemma_construction_header_wf(self@, MAX_DEPTH as nat);
            }
        }
        cbor::encode(&self.header_value())
    }

    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h@ == construction_hash(self@),
    {
        Hash::of(self.header().as_slice())
    }

    /// Whether every obligation is discharged.
    pub fn is_complete(&self) -> bool {
        self.holes.0.is_empty()
    }

    /// The content hashes of the holes.
    pub(crate) fn hole_hashes(&self) -> (r: BTreeSet<Hash>)
        ensures
            r@ == self@.holes.dom(),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;

        let ghost m = self.holes.0@;
        let mut set: BTreeSet<Hash> = BTreeSet::new();
        let mut it = self.holes.0.keys();
        let ghost all = IteratorSpec::remaining(&it).unref();
        let ghost mut done: Seq<Hash> = Seq::empty();
        proof {
            broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;

            let rem = IteratorSpec::remaining(&it);
            assert(vstd::std_specs::btree::key_obeys_cmp_spec::<Hash>());
            vstd::std_specs::btree::axiom_increasing_seq_meaning::<&Hash>(rem);
            assert forall|a: int, b: int| 0 <= a < b < all.len() implies #[trigger] hash_lt()(
                all[a],
                all[b],
            ) by {
                assert(OrdSpec::cmp_spec(&rem[a], &rem[b]) is Less);
                assert(all[a] == *rem[a]);
                assert(all[b] == *rem[b]);
            }
            lemma_listing(m.dom(), all);
            assert(self.holes@.dom() =~= m.dom());
        }
        loop
            invariant
                IteratorSpec::decrease(&it) is Some,
                IteratorSpec::obeys_prophetic_iter_laws(&it),
                all == done + IteratorSpec::remaining(&it).unref(),
                set@ == done.to_set(),
            ensures
                done == all,
            decreases IteratorSpec::decrease(&it)->0,
        {
            let ghost before = IteratorSpec::remaining(&it).unref();
            match it.next() {
                Some(hash) => {
                    proof {
                        assert(before[0] == *hash);
                        assert(IteratorSpec::remaining(&it).unref() =~= before.drop_first());
                        done.lemma_push_to_set_commute(*hash);
                        done = done.push(*hash);
                        assert(all =~= done + IteratorSpec::remaining(&it).unref());
                    }
                    set.insert(*hash);
                },
                None => {
                    assert(done =~= all);
                    break;
                },
            }
        }
        proof {
            lemma_listing_exists(m.dom());
        }
        set
    }

    /// The header's fields, in canonical key order.
    fn header_value(&self) -> (v: Value)
        ensures
            view_value(v) == SValue::Map(construction_header_entries(self@)),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;

        let ghost m = self.holes.0@;
        let mut holes: Vec<Value> = Vec::new();
        let mut it = self.holes.0.keys();
        let ghost all = IteratorSpec::remaining(&it).unref();
        let ghost mut done: Seq<Hash> = Seq::empty();
        proof {
            broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;

            let rem = IteratorSpec::remaining(&it);
            assert(vstd::std_specs::btree::key_obeys_cmp_spec::<Hash>());
            vstd::std_specs::btree::axiom_increasing_seq_meaning::<&Hash>(rem);
            assert forall|a: int, b: int| 0 <= a < b < all.len() implies #[trigger] hash_lt()(
                all[a],
                all[b],
            ) by {
                assert(OrdSpec::cmp_spec(&rem[a], &rem[b]) is Less);
                assert(all[a] == *rem[a]);
                assert(all[b] == *rem[b]);
            }
            lemma_listing(m.dom(), all);
            assert(self.holes@.dom() =~= m.dom());
        }
        loop
            invariant
                IteratorSpec::decrease(&it) is Some,
                IteratorSpec::obeys_prophetic_iter_laws(&it),
                all == done + IteratorSpec::remaining(&it).unref(),
                holes@.len() == done.len(),
                forall|j: int|
                    0 <= j < done.len() ==> view_value(#[trigger] holes@[j]) == hash_sv(done[j]),
            ensures
                done == all,
            decreases IteratorSpec::decrease(&it)->0,
        {
            let ghost before = IteratorSpec::remaining(&it).unref();
            match it.next() {
                Some(hash) => {
                    proof {
                        assert(before[0] == *hash);
                        assert(IteratorSpec::remaining(&it).unref() =~= before.drop_first());
                        done = done.push(*hash);
                        assert(all =~= done + IteratorSpec::remaining(&it).unref());
                    }
                    holes.push(wire::hash(hash));
                },
                None => {
                    assert(done =~= all);
                    break;
                },
            }
        }
        proof {
            lemma_view_items_index(holes@);
            assert(view_items(holes@) =~= all.map_values(|h: Hash| hash_sv(h)));
        }
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("deps", wire::hash_set(&self.deps)));
        entries.push(entry("goal", wire::hash(&self.goal)));
        entries.push(entry("term", wire::hash(&Hash::of(self.term.as_slice()))));
        entries.push(entry("type", wire::text("construction")));
        entries.push(entry("holes", Value::Array(holes)));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= construction_header_entries(self@));
        }
        Value::Map(entries)
    }

    /// The construction's fields, in canonical key order.
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == construction_sv(self@),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;

        let ghost m = self.holes.0@;
        let mut holes: Vec<Value> = Vec::new();
        let mut it = self.holes.0.values();
        let ghost all = IteratorSpec::remaining(&it).unref();
        let ghost ks = choose|ks: Seq<Hash>|
            {
                &&& vstd::std_specs::btree::increasing_seq(ks)
                &&& ks.to_set() == m.dom()
                &&& ks.no_duplicates()
                &&& IteratorSpec::remaining(&it) == ks.map(|i: int, k| &m[k])
            };
        let ghost mut done: Seq<Goal> = Seq::empty();
        proof {
            assert(vstd::std_specs::btree::key_obeys_cmp_spec::<Hash>());
            vstd::std_specs::btree::axiom_increasing_seq_meaning::<Hash>(ks);
            assert forall|a: int, b: int| 0 <= a < b < ks.len() implies #[trigger] hash_lt()(
                ks[a],
                ks[b],
            ) by {
                assert(ks[a].cmp_spec(&ks[b]) is Less);
            }
            lemma_listing(m.dom(), ks);
            assert(self.holes@.dom() =~= m.dom());
            assert forall|j: int| 0 <= j < all.len() implies #[trigger] all[j] == m[ks[j]] by {}
        }
        loop
            invariant
                IteratorSpec::decrease(&it) is Some,
                IteratorSpec::obeys_prophetic_iter_laws(&it),
                all == done + IteratorSpec::remaining(&it).unref(),
                holes@.len() == done.len(),
                forall|j: int|
                    0 <= j < done.len() ==> view_value(#[trigger] holes@[j]) == goal_sv(done[j]@),
            ensures
                done == all,
            decreases IteratorSpec::decrease(&it)->0,
        {
            let ghost before = IteratorSpec::remaining(&it).unref();
            match it.next() {
                Some(g) => {
                    proof {
                        assert(before[0] == *g);
                        assert(IteratorSpec::remaining(&it).unref() =~= before.drop_first());
                        done = done.push(*g);
                        assert(all =~= done + IteratorSpec::remaining(&it).unref());
                    }
                    holes.push(g.to_value());
                },
                None => {
                    assert(done =~= all);
                    break;
                },
            }
        }
        proof {
            lemma_view_items_index(holes@);
            assert(view_items(holes@) =~= ks.map_values(|h: Hash| goal_sv(self.holes@[h])));
        }
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("deps", wire::hash_set(&self.deps)));
        entries.push(entry("goal", wire::hash(&self.goal)));
        entries.push(entry("term", wire::bytes(self.term.as_slice())));
        entries.push(entry("type", wire::text("construction")));
        entries.push(entry("holes", Value::Array(holes)));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= construction_entries(self@));
        }
        Value::Map(entries)
    }

    pub(crate) fn from_value(value: Value) -> (r: Result<Construction, Error>)
        ensures
            r matches Ok(x) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> wf_construction(x@) && view_value(value)
                    == construction_sv(x@),
            forall|c: SConstruction|
                wf_holes(c.holes) && view_value(value) == #[trigger] construction_sv(c) ==> (r matches Ok(
                    x,
                ) && x@ == c),
    {
        let ghost v = view_value(value);
        proof {
            assert forall|c: SConstruction| v == #[trigger] construction_sv(c) implies first(
                construction_entries(c),
                utf8("type"),
                3,
            ) by {
                lemma_construction_rest(c);
            }
        }
        let f = Fields::of(value, "construction")?;
        proof {
            assert forall|c: SConstruction| v == #[trigger] construction_sv(c) implies f@
                == construction_entries(c).remove(3) by {
                assert(first(construction_entries(c), utf8("type"), 3));
            }
        }
        Construction::from_fields(f)
    }

    fn from_fields(f: Fields) -> (r: Result<Construction, Error>)
        requires
            f.inv(),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("construction"@))),
        ensures
            r matches Ok(x) ==> forall|d: nat| #[trigger]
                wf(SValue::Map(f.orig@), d) ==> wf_construction(x@) && f.orig@ == construction_entries(
                    x@,
                ),
            forall|c: SConstruction|
                wf_holes(c.holes) && f@ == (#[trigger] construction_entries(c)).remove(3) ==> (r matches Ok(
                    x,
                ) && x@ == c),
    {
        let mut f = f;
        let ghost orig = f.orig@;
        let ghost rest = f@;
        let ghost has = exists|c: SConstruction|
            wf_holes(c.holes) && rest == construction_entries(c).remove(3);
        let ghost c0 = choose|c: SConstruction|
            wf_holes(c.holes) && rest == construction_entries(c).remove(3);
        let ghost e0 = construction_entries(c0);
        proof {
            lemma_construction_rest(c0);
            assert forall|c: SConstruction|
                wf_holes(c.holes) && rest == (#[trigger] construction_entries(c)).remove(3) implies has by {}
        }
        let v = f.required("goal")?;
        let ghost gv = view_value(v);
        proof {
            if has {
                assert(f@ == seq![e0[0], e0[2], e0[4]]);
            }
        }
        let goal = wire::to_hash(&v)?;
        let v = f.required("term")?;
        let ghost tv = view_value(v);
        proof {
            if has {
                assert(f@ == seq![e0[0], e0[4]]);
            }
        }
        let term = wire::to_bytes(v)?;
        let v = f.required("holes")?;
        let ghost hv = view_value(v);
        proof {
            if has {
                assert(f@ == seq![e0[0]]);
            }
        }
        let holes = holes(v)?;
        let v = f.required("deps")?;
        let ghost dv = view_value(v);
        proof {
            if has {
                assert(f@ == Seq::<(Seq<u8>, SValue)>::empty());
            }
        }
        let deps = wire::to_hash_set(v)?;
        f.finish()?;
        let r = Construction { goal, term, holes, deps };
        proof {
            assert(orig.len() == 5);
            assert(orig.contains((utf8("goal"), gv)));
            assert(orig.contains((utf8("term"), tv)));
            assert(orig.contains((utf8("holes"), hv)));
            assert(orig.contains((utf8("deps"), dv)));
            assert forall|d: nat| #[trigger] wf(SValue::Map(orig), d) implies wf_construction(r@) && orig
                == construction_entries(r@) by {
                let e = construction_entries(r@);
                lemma_wf_entries_index(orig, (d - 1) as nat);
                let i = choose|i: int| 0 <= i < orig.len() && orig[i] == (utf8("holes"), hv);
                assert(wf(orig[i].1, (d - 1) as nat));
                assert(hv == holes_sv(r@.holes));
                assert(orig.contains(e[0]));
                assert(orig.contains(e[1]));
                assert(orig.contains(e[2]));
                assert(orig.contains(e[3]));
                assert(orig.contains(e[4]));
                lemma_wf_entries_sorted(orig, (d - 1) as nat);
                lemma_construction_keys();
                lemma_entry_lt_strict();
                assert(entry_lt()(e[0], e[1]) && entry_lt()(e[1], e[2]) && entry_lt()(e[2], e[3])
                    && entry_lt()(e[3], e[4]));
                lemma_sorted_by_chain(e, entry_lt());
                lemma_entries_determined(orig, e);
                lemma_wf_entries_5(orig, (d - 1) as nat);
                lemma_listing_len(r@.deps);
            }
            assert forall|c: SConstruction|
                wf_holes(c.holes) && rest == (#[trigger] construction_entries(c)).remove(3) implies r@
                == c by {
                lemma_construction_rest(c);
                let ec = construction_entries(c);
                assert(rest[1] == ec[1] && rest[2] == ec[2] && rest[3] == ec[4] && rest[0] == ec[0]);
                assert(rest[1] == e0[1] && rest[2] == e0[2] && rest[3] == e0[4] && rest[0] == e0[0]);
                assert(gv == hash_sv(c.goal));
                assert(hv == holes_sv(c.holes));
                assert(dv == hash_set_sv(c.deps));
                assert(tv == SValue::Bytes(c.term));
            }
        }
        Ok(r)
    }
}

impl Definition {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(definition_sv(self@)),
    {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Definition, Error>)
        ensures
            r matches Ok(d) ==> wf_definition(d@) && bytes@ == enc(definition_sv(d@)),
            forall|d: SDefinition|
                wf_definition(d) && bytes@ == #[trigger] enc(definition_sv(d)) ==> (r matches Ok(x)
                    && x@ == d),
    {
        proof {
            assert forall|d: SDefinition| wf_definition(d) implies wf(
                definition_sv(d),
                MAX_DEPTH as nat,
            ) by {
                lemma_object_wf(
                    (utf8("body"), SValue::Bytes(d.body)),
                    "definition"@,
                    d.context,
                    d.spec_lang,
                    MAX_DEPTH as nat,
                );
            }
        }
        let value = decode_value(bytes)?;
        proof {
            assert forall|d: SDefinition|
                wf_definition(d) && bytes@ == #[trigger] enc(definition_sv(d)) implies view_value(value)
                == definition_sv(d) by {
                theorem_injective(view_value(value), definition_sv(d));
            }
        }
        Definition::from_value(value)
    }

    /// The encoding of the header, whose SHA-256 digest is the content hash.
    pub fn header(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(SValue::Map(definition_header_entries(self@))),
            wf_definition(self@) ==> wf(SValue::Map(definition_header_entries(self@)), MAX_DEPTH as nat),
    {
        proof {
            if wf_definition(self@) {
                lemma_object_wf(
                    (utf8("body"), SValue::Bytes(multihash(spec_sha256(self@.body)@))),
                    "definition"@,
                    self@.context,
                    self@.spec_lang,
                    MAX_DEPTH as nat,
                );
            }
        }
        cbor::encode(&self.header_value())
    }

    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h@ == definition_hash(self@),
    {
        Hash::of(self.header().as_slice())
    }

    /// The header's fields, in canonical key order.
    fn header_value(&self) -> (v: Value)
        ensures
            view_value(v) == SValue::Map(definition_header_entries(self@)),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("body", wire::hash(&Hash::of(self.body.as_slice()))));
        entries.push(entry("type", wire::text("definition")));
        entries.push(entry("context", wire::hash_set(&self.context)));
        entries.push(entry("spec_lang", wire::text(self.spec_lang.as_str())));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= definition_header_entries(self@));
        }
        Value::Map(entries)
    }

    /// The definition's fields, in canonical key order.
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == definition_sv(self@),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("body", wire::bytes(self.body.as_slice())));
        entries.push(entry("type", wire::text("definition")));
        entries.push(entry("context", wire::hash_set(&self.context)));
        entries.push(entry("spec_lang", wire::text(self.spec_lang.as_str())));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= definition_entries(self@));
        }
        Value::Map(entries)
    }

    pub(crate) fn from_value(value: Value) -> (r: Result<Definition, Error>)
        ensures
            r matches Ok(x) ==> {
                &&& x@.spec_lang.len() > 0
                &&& forall|d: nat| #[trigger]
                    wf(view_value(value), d) ==> wf_definition(x@) && view_value(value)
                        == definition_sv(x@)
            },
            forall|x: SDefinition|
                view_value(value) == #[trigger] definition_sv(x) && x.spec_lang.len() > 0 ==> (r matches Ok(
                    y,
                ) && y@ == x),
    {
        let ghost v = view_value(value);
        proof {
            lemma_keys();
            assert forall|x: SDefinition| v == #[trigger] definition_sv(x) implies first(
                definition_entries(x),
                utf8("type"),
                1,
            ) by {
                lemma_object_rest(
                    (utf8("body"), SValue::Bytes(x.body)),
                    "definition"@,
                    x.context,
                    x.spec_lang,
                );
            }
        }
        let f = Fields::of(value, "definition")?;
        proof {
            assert forall|x: SDefinition| v == #[trigger] definition_sv(x) implies f@
                == definition_entries(x).remove(1) by {
                assert(first(definition_entries(x), utf8("type"), 1));
            }
        }
        let r = Definition::from_fields(f);
        proof {
            if r is Ok {
                let x = r->Ok_0;
                assert forall|d: nat| #[trigger] wf(v, d) implies wf_definition(x@) && v == definition_sv(
                    x@,
                ) by {
                    lemma_wf_entries_sorted(f.orig@, (d - 1) as nat);
                    lemma_object_bounds(
                        (utf8("body"), SValue::Bytes(x@.body)),
                        "definition"@,
                        x@.context,
                        x@.spec_lang,
                        d,
                    );
                }
            }
        }
        r
    }

    fn from_fields(f: Fields) -> (r: Result<Definition, Error>)
        requires
            f.inv(),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("definition"@))),
        ensures
            r matches Ok(x) ==> {
                &&& x@.spec_lang.len() > 0
                &&& (sorted_by(f.orig@, entry_lt()) ==> f.orig@ == definition_entries(x@))
            },
            forall|x: SDefinition|
                f@ == (#[trigger] definition_entries(x)).remove(1) && x.spec_lang.len() > 0 ==> (r matches Ok(
                    y,
                ) && y@ == x),
    {
        let (spec_lang, body, context) = object_fields(f, "body", Ghost("definition"@))?;
        Ok(Definition { spec_lang, body, context })
    }
}

proof fn lemma_type_entry(o: SObject)
    ensures
        first(entries_of(o), utf8("type"), type_index(o)),
        entries_of(o)[type_index(o)].1 == text_sv(kind_of(o)),
{
    match o {
        SObject::Goal(g) => lemma_object_rest(
            (utf8("spec"), SValue::Bytes(g.spec)),
            "goal"@,
            g.context,
            g.spec_lang,
        ),
        SObject::Construction(c) => lemma_construction_rest(c),
        SObject::Definition(d) => lemma_object_rest(
            (utf8("body"), SValue::Bytes(d.body)),
            "definition"@,
            d.context,
            d.spec_lang,
        ),
    }
}

proof fn lemma_object_sv_wf(o: SObject)
    requires
        wf_object(o),
    ensures
        wf(object_sv(o), MAX_DEPTH as nat),
{
    match o {
        SObject::Goal(g) => lemma_object_wf(
            (utf8("spec"), SValue::Bytes(g.spec)),
            "goal"@,
            g.context,
            g.spec_lang,
            MAX_DEPTH as nat,
        ),
        SObject::Construction(c) => lemma_construction_wf(c, MAX_DEPTH as nat),
        SObject::Definition(d) => lemma_object_wf(
            (utf8("body"), SValue::Bytes(d.body)),
            "definition"@,
            d.context,
            d.spec_lang,
            MAX_DEPTH as nat,
        ),
    }
}

impl Object {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(object_sv(self@)),
    {
        cbor::encode(&self.to_value())
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Object, Error>)
        ensures
            r matches Ok(o) ==> wf_object(o@) && bytes@ == enc(object_sv(o@)),
            forall|o: SObject|
                wf_object(o) && bytes@ == #[trigger] enc(object_sv(o)) ==> (r matches Ok(x) && x@
                    == o),
    {
        proof {
            assert forall|o: SObject| wf_object(o) implies wf(object_sv(o), MAX_DEPTH as nat) by {
                lemma_object_sv_wf(o);
            }
        }
        let value = decode_value(bytes)?;
        let ghost v = view_value(value);
        proof {
            assert forall|o: SObject| wf_object(o) && bytes@ == #[trigger] enc(object_sv(o)) implies v
                == object_sv(o) && first(entries_of(o), utf8("type"), type_index(o))
                && entries_of(o)[type_index(o)].1 == text_sv(kind_of(o)) by {
                theorem_injective(v, object_sv(o));
                lemma_type_entry(o);
            }
        }
        let (kind, fields) = Fields::any(value)?;
        proof {
            assert forall|d: nat| #[trigger] wf(v, d) implies wf(SValue::Map(fields.orig@), d) by {}
        }
        match Object::from_kind(kind.as_str(), fields)? {
            Some(o) => Ok(o),
            None => Err(Error::Invalid("not an object")),
        }
    }

    pub fn header(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(SValue::Map(header_entries_of(self@))),
            wf_object(self@) ==> wf(SValue::Map(header_entries_of(self@)), MAX_DEPTH as nat),
    {
        match self {
            Object::Goal(g) => g.header(),
            Object::Construction(c) => c.header(),
            Object::Definition(d) => d.header(),
        }
    }

    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h@ == spec_sha256(enc(SValue::Map(header_entries_of(self@))))@,
    {
        Hash::of(self.header().as_slice())
    }

    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == object_sv(self@),
    {
        match self {
            Object::Goal(g) => g.to_value(),
            Object::Construction(c) => c.to_value(),
            Object::Definition(d) => d.to_value(),
        }
    }

    /// The object of this kind, or `None` if `kind` is not an object's.
    pub(crate) fn from_kind(kind: &str, fields: Fields) -> (r: Result<Option<Object>, Error>)
        requires
            fields.inv(),
            fields.taken@ == 1,
            fields.orig@.contains((utf8("type"), text_sv(kind@))),
        ensures
            r matches Ok(Some(o)) ==> forall|d: nat| #[trigger]
                wf(SValue::Map(fields.orig@), d) ==> wf_object(o@) && fields.orig@ == entries_of(o@),
            forall|o: SObject|
                wf_object(o) && kind@ == kind_of(o) && fields@ == (#[trigger] entries_of(o)).remove(
                    type_index(o),
                ) ==> (r matches Ok(Some(x)) && x@ == o),
    {
        proof {
            lemma_keys();
            assert("goal"@ != "construction"@ && "goal"@ != "definition"@ && "construction"@
                != "definition"@) by {
                assert(utf8("goal").len() != utf8("construction").len());
                assert(utf8("goal").len() != utf8("definition").len());
                assert(utf8("construction").len() != utf8("definition").len());
            }
            assert forall|d: nat| #[trigger] wf(SValue::Map(fields.orig@), d) implies sorted_by(
                fields.orig@,
                entry_lt(),
            ) by {
                lemma_wf_entries_sorted(fields.orig@, (d - 1) as nat);
            }
        }
        let ghost orig = fields.orig@;
        if wire::str_eq(kind, "goal") {
            let g = Goal::from_fields(fields)?;
            proof {
                assert forall|d: nat| #[trigger] wf(SValue::Map(orig), d) implies wf_goal(g@) by {
                    lemma_object_bounds(
                        (utf8("spec"), SValue::Bytes(g@.spec)),
                        "goal"@,
                        g@.context,
                        g@.spec_lang,
                        d,
                    );
                }
            }
            return Ok(Some(Object::Goal(g)));
        }
        if wire::str_eq(kind, "construction") {
            return Ok(Some(Object::Construction(Construction::from_fields(fields)?)));
        }
        if wire::str_eq(kind, "definition") {
            let x = Definition::from_fields(fields)?;
            proof {
                assert forall|d: nat| #[trigger] wf(SValue::Map(orig), d) implies wf_definition(x@) by {
                    lemma_object_bounds(
                        (utf8("body"), SValue::Bytes(x@.body)),
                        "definition"@,
                        x@.context,
                        x@.spec_lang,
                        d,
                    );
                }
            }
            return Ok(Some(Object::Definition(x)));
        }
        Ok(None)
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

proof fn lemma_holes_wf(m: Map<Hash, SGoal>, d: nat)
    requires
        d >= 3,
        wf_holes(m),
    ensures
        wf(holes_sv(m), d),
{
    let l = listing(m.dom());
    lemma_listing_exists(m.dom());
    lemma_listing_len(m.dom());
    let xs = l.map_values(|h: Hash| goal_sv(m[h]));
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] wf(xs[i], (d - 1) as nat) by {
        broadcast use Seq::to_set_ensures;

        assert(l.to_set().contains(l[i]));
        assert(m.contains_key(l[i]));
        let g = m[l[i]];
        lemma_object_wf(
            (utf8("spec"), SValue::Bytes(g.spec)),
            "goal"@,
            g.context,
            g.spec_lang,
            (d - 1) as nat,
        );
    }
    lemma_wf_items_all(xs, (d - 1) as nat);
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

pub(crate) proof fn lemma_wf_entries_5(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        es.len() == 5,
    ensures
        wf_entries(es, d) == {
            &&& wf_text(es[0].0) && wf(es[0].1, d)
            &&& wf_text(es[1].0) && wf(es[1].1, d)
            &&& wf_text(es[2].0) && wf(es[2].1, d)
            &&& wf_text(es[3].0) && wf(es[3].1, d)
            &&& wf_text(es[4].0) && wf(es[4].1, d)
            &&& key_lt(es[0].0, es[1].0) && key_lt(es[1].0, es[2].0) && key_lt(es[2].0, es[3].0)
            &&& key_lt(es[3].0, es[4].0)
        },
{
    let e1 = es.drop_first();
    assert(e1.len() == 4);
    lemma_wf_entries_4(e1, d);
    assert(e1[0] == es[1] && e1[1] == es[2] && e1[2] == es[3] && e1[3] == es[4]);
    assert(wf_entries(es, d) == (wf_text(es[0].0) && wf(es[0].1, d) && key_lt(es[0].0, es[1].0)
        && wf_entries(e1, d)));
}

pub(crate) proof fn lemma_construction_keys()
    ensures
        key_lt(utf8("deps"), utf8("goal")),
        key_lt(utf8("goal"), utf8("term")),
        key_lt(utf8("term"), utf8("type")),
        key_lt(utf8("type"), utf8("holes")),
        wf_text(utf8("deps")),
        wf_text(utf8("goal")),
        wf_text(utf8("term")),
        wf_text(utf8("type")),
        wf_text(utf8("holes")),
        wf_text(encode_utf8("construction"@)),
{
    lemma_keys();
    lemma_short_key_lt(utf8("deps"), utf8("goal"));
    lemma_short_key_lt(utf8("goal"), utf8("term"));
    lemma_short_key_lt(utf8("term"), utf8("type"));
    assert(utf8("term").drop_first() =~= seq![101u8, 114, 109]);
    assert(utf8("type").drop_first() =~= seq![121u8, 112, 101]);
    assert(seq_lt(seq![101u8, 114, 109], seq![121u8, 112, 101]));
    lemma_short_key_lt(utf8("type"), utf8("holes"));
    lemma_encode_utf8_valid("deps"@);
    lemma_encode_utf8_valid("goal"@);
    lemma_encode_utf8_valid("term"@);
    lemma_encode_utf8_valid("type"@);
    lemma_encode_utf8_valid("holes"@);
    lemma_encode_utf8_valid("construction"@);
    assert(encode_utf8("construction"@) == utf8("construction"));
}

proof fn lemma_construction_wf(c: SConstruction, d: nat)
    requires
        d >= 4,
        wf_construction(c),
    ensures
        wf(construction_sv(c), d),
{
    lemma_construction_keys();
    lemma_hash_set_wf(c.deps, (d - 1) as nat);
    lemma_holes_wf(c.holes, (d - 1) as nat);
    assert(c.goal@.len() == 32);
    let es = construction_entries(c);
    lemma_wf_entries_5(es, (d - 1) as nat);
    assert(wf(es[1].1, (d - 1) as nat));
    assert(wf_text(es[3].1->Text_0));
}

proof fn lemma_construction_header_wf(c: SConstruction, d: nat)
    requires
        d >= 2,
        wf_construction(c),
    ensures
        wf(SValue::Map(construction_header_entries(c)), d),
{
    lemma_construction_keys();
    lemma_hash_set_wf(c.deps, (d - 1) as nat);
    lemma_hash_set_wf(c.holes.dom(), (d - 1) as nat);
    assert(c.goal@.len() == 32);
    let es = construction_header_entries(c);
    lemma_wf_entries_5(es, (d - 1) as nat);
    assert(wf(es[1].1, (d - 1) as nat));
    assert(wf(es[2].1, (d - 1) as nat));
    assert(wf_text(es[3].1->Text_0));
}

/// The rest of a construction's entries, once `"type"` is taken, and the order the reader takes
/// them in.
proof fn lemma_construction_rest(c: SConstruction)
    ensures
        ({
            let es = construction_entries(c);
            let rest = es.remove(3);
            &&& first(es, utf8("type"), 3)
            &&& rest == seq![es[0], es[1], es[2], es[4]]
            &&& first(rest, utf8("goal"), 1)
            &&& rest.remove(1) == seq![es[0], es[2], es[4]]
            &&& first(seq![es[0], es[2], es[4]], utf8("term"), 1)
            &&& seq![es[0], es[2], es[4]].remove(1) == seq![es[0], es[4]]
            &&& first(seq![es[0], es[4]], utf8("holes"), 1)
            &&& seq![es[0], es[4]].remove(1) == seq![es[0]]
            &&& first(seq![es[0]], utf8("deps"), 0)
            &&& seq![es[0]].remove(0) == Seq::<(Seq<u8>, SValue)>::empty()
        }),
{
    lemma_keys();
    let es = construction_entries(c);
    let rest = es.remove(3);
    assert(rest =~= seq![es[0], es[1], es[2], es[4]]);
    assert(rest.remove(1) =~= seq![es[0], es[2], es[4]]);
    assert(seq![es[0], es[2], es[4]].remove(1) =~= seq![es[0], es[4]]);
    assert(seq![es[0], es[4]].remove(1) =~= seq![es[0]]);
    assert(seq![es[0]].remove(0) =~= Seq::<(Seq<u8>, SValue)>::empty());
    assert(utf8("deps") != utf8("type"));
    assert(utf8("goal") != utf8("type"));
    assert(utf8("term") != utf8("type"));
    assert(utf8("deps") != utf8("goal"));
    assert(utf8("deps") != utf8("term"));
    assert(utf8("deps") != utf8("holes"));
}

/// The holes in an array of goals, which must be in strictly ascending order of content hash.
fn holes(value: Value) -> (r: Result<Holes, Error>)
    ensures
        r matches Ok(h) ==> forall|d: nat| #[trigger]
            wf(view_value(value), d) ==> wf_holes(h@) && view_value(value) == holes_sv(h@),
        forall|m: Map<Hash, SGoal>|
            wf_holes(m) && view_value(value) == #[trigger] holes_sv(m) ==> (r matches Ok(x) && x@
                == m),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;

    let ghost v = view_value(value);
    let arr = wire::to_array(value)?;
    let ghost orig = arr@;
    let ghost xs = view_items(arr@);
    let ghost n = arr@.len() as int;
    proof {
        lemma_view_items_index(arr@);
    }
    let mut items = wire::reversed(arr);
    let mut holes: BTreeMap<Hash, Goal> = BTreeMap::new();
    let mut last: Option<Hash> = None;
    let ghost mut hs: Seq<Hash> = Seq::empty();
    let ghost mut gs: Seq<SGoal> = Seq::empty();
    proof {
        assert(holes@.dom() =~= hs.to_set());
    }
    loop
        invariant
            v == view_value(value),
            v == SValue::Array(xs),
            xs.len() == n,
            forall|k: int| 0 <= k < n ==> #[trigger] xs[k] == view_value(orig[k]),
            hs.len() == gs.len(),
            hs.len() + items@.len() == n,
            forall|k: int| 0 <= k < items@.len() ==> #[trigger] items@[k] == orig[n - 1 - k],
            sorted_by(hs, hash_lt()),
            hs.len() > 0 ==> last == Some(hs[hs.len() - 1]),
            hs.len() == 0 ==> last is None,
            holes@.dom() == hs.to_set(),
            forall|k: int| 0 <= k < hs.len() ==> (#[trigger] holes@[hs[k]])@ == gs[k],
            forall|k: int|
                0 <= k < hs.len() ==> (#[trigger] gs[k]).spec_lang.len() > 0 && hs[k]@ == goal_hash(
                    gs[k],
                ),
            forall|k: int, d: nat|
                0 <= k < hs.len() && #[trigger] wf(xs[k], d) ==> xs[k] == goal_sv(gs[k]) && wf_goal(
                    gs[k],
                ),
            forall|m: Map<Hash, SGoal>|
                wf_holes(m) && v == #[trigger] holes_sv(m) ==> {
                    &&& hs == listing(m.dom()).take(hs.len() as int)
                    &&& forall|k: int| 0 <= k < hs.len() ==> gs[k] == m[#[trigger] hs[k]]
                },
        ensures
            items@.len() == 0,
        decreases items.len(),
    {
        let ghost j = hs.len() as int;
        let ghost before = items@;
        let item = match items.pop() {
            Some(item) => item,
            None => break,
        };
        proof {
            assert(item == before[before.len() - 1]);
            assert(item == orig[j]);
            assert(xs[j] == view_value(item));
            assert forall|m: Map<Hash, SGoal>| wf_holes(m) && v == #[trigger] holes_sv(m) implies {
                &&& view_value(item) == goal_sv(m[listing(m.dom())[j]])
                &&& m[listing(m.dom())[j]].spec_lang.len() > 0
            } by {
                broadcast use Seq::to_set_ensures;

                lemma_listing_exists(m.dom());
                let l = listing(m.dom());
                assert(l.map_values(|h: Hash| goal_sv(m[h]))[j] == xs[j]);
                assert(l.to_set().contains(l[j]));
                assert(m.contains_key(l[j]));
            }
        }
        let goal = Goal::from_value(item)?;
        let hash = goal.content_hash();
        proof {
            assert forall|m: Map<Hash, SGoal>| wf_holes(m) && v == #[trigger] holes_sv(m) implies hash
                == listing(m.dom())[j] by {
                broadcast use Seq::to_set_ensures;

                lemma_listing_exists(m.dom());
                let l = listing(m.dom());
                assert(l.to_set().contains(l[j]));
                assert(m.contains_key(l[j]));
                assert(view_value(item) == goal_sv(m[l[j]]));
                assert(goal@ == m[l[j]]);
                assert(hash@ == l[j]@);
            }
        }
        if let Some(prev) = last {
            proof {
                assert(prev == hs[j - 1]);
            }
            match prev.cmp(&hash) {
                core::cmp::Ordering::Less => {},
                _ => {
                    proof {
                        assert forall|m: Map<Hash, SGoal>|
                            !(wf_holes(m) && v == #[trigger] holes_sv(m)) by {
                            if wf_holes(m) && v == holes_sv(m) {
                                lemma_listing_exists(m.dom());
                                let l = listing(m.dom());
                                assert(hs[j - 1] == l.take(j)[j - 1]);
                                assert(hash_lt()(l[j - 1], l[j]));
                            }
                        }
                    }
                    return Err(
                        Error::Invalid("holes not in strictly ascending order of content hash"),
                    );
                },
            }
        }
        let ghost old_hs = hs;
        let ghost old_gs = gs;
        let ghost prior = holes@;
        let ghost g = goal@;
        let ghost x = view_value(item);
        holes.insert(hash, goal);
        last = Some(hash);
        proof {
            lemma_hash_lt_strict();
            if j > 0 {
                assert(hash_lt()(old_hs[j - 1], hash));
            }
            hs = old_hs.push(hash);
            gs = old_gs.push(g);
            assert forall|a: int, b: int| 0 <= a < b < hs.len() implies #[trigger] hash_lt()(
                hs[a],
                hs[b],
            ) by {
                if b < j {
                    assert(hash_lt()(old_hs[a], old_hs[b]));
                } else if a < j - 1 {
                    assert(hash_lt()(old_hs[a], old_hs[j - 1]));
                }
            }
            old_hs.lemma_push_to_set_commute(hash);
            assert(holes@ == prior.insert(hash, goal));
            assert(holes@.dom() =~= hs.to_set());
            assert forall|k: int| 0 <= k < hs.len() implies (#[trigger] holes@[hs[k]])@ == gs[k] by {
                if k < j {
                    assert(hs[j] == hash);
                    assert(hash_lt()(hs[k], hs[j]));
                    lemma_seq_lt_irreflexive(hash@);
                    assert(hs[k] != hash);
                    assert(hs[k] == old_hs[k]);
                }
            }
            assert forall|k: int|
                0 <= k < hs.len() implies (#[trigger] gs[k]).spec_lang.len() > 0 && hs[k]@
                == goal_hash(gs[k]) by {
                if k < j {
                    assert(gs[k] == old_gs[k]);
                    assert(hs[k] == old_hs[k]);
                }
            }
            assert forall|k: int, d: nat|
                0 <= k < hs.len() && #[trigger] wf(xs[k], d) implies xs[k] == goal_sv(gs[k])
                && wf_goal(gs[k]) by {
                if k < j {
                    assert(gs[k] == old_gs[k]);
                } else {
                    assert(xs[k] == x);
                }
            }
            assert forall|m: Map<Hash, SGoal>| wf_holes(m) && v == #[trigger] holes_sv(m) implies {
                &&& hs == listing(m.dom()).take(hs.len() as int)
                &&& forall|k: int| 0 <= k < hs.len() ==> gs[k] == m[#[trigger] hs[k]]
            } by {
                let l = listing(m.dom());
                assert(old_hs == l.take(j));
                assert(hash == l[j]);
                assert(hs =~= l.take(j + 1));
                assert forall|k: int| 0 <= k < hs.len() implies gs[k] == m[#[trigger] hs[k]] by {
                    if k < j {
                        assert(gs[k] == old_gs[k]);
                        assert(hs[k] == old_hs[k]);
                    }
                }
            }
            assert forall|k: int| 0 <= k < items@.len() implies #[trigger] items@[k] == orig[n - 1
                - k] by {
                assert(items@[k] == before[k]);
            }
        }
    }
    let ghost hm = holes@;
    let r = Holes(holes);
    proof {
        broadcast use Seq::to_set_ensures;

        let mm = r@;
        assert(mm == hm.map_values(|g: Goal| g@));
        lemma_hash_lt_strict();
        lemma_listing(hm.dom(), hs);
        assert(mm.dom() == hm.dom());
        assert forall|k: int| 0 <= k < hs.len() implies #[trigger] mm[hs[k]] == gs[k] by {
            assert(hm.contains_key(hs[k]));
        }
        assert(hs.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < hs.len() && 0 <= b < hs.len() && a != b implies hs[a]
                != hs[b] by {
                if a < b {
                    assert(hash_lt()(hs[a], hs[b]));
                } else {
                    assert(hash_lt()(hs[b], hs[a]));
                }
            }
        }
        hs.unique_seq_to_set();
        assert forall|d: nat| #[trigger] wf(v, d) implies wf_holes(mm) && v == holes_sv(mm) by {
            lemma_wf_items_index(xs, (d - 1) as nat);
            assert forall|k: int| 0 <= k < hs.len() implies xs[k] == goal_sv(gs[k]) && wf_goal(gs[k]) by {
                assert(wf(xs[k], (d - 1) as nat));
            }
            assert(xs =~= hs.map_values(|h: Hash| goal_sv(mm[h])));
            assert forall|h: Hash| #[trigger] mm.contains_key(h) implies wf_goal(mm[h]) && h@
                == goal_hash(mm[h]) by {
                assert(hs.to_set().contains(h));
                let k = choose|k: int| 0 <= k < hs.len() && hs[k] == h;
                assert(xs[k] == goal_sv(gs[k]) && wf_goal(gs[k]));
            }
        }
        assert forall|m: Map<Hash, SGoal>| wf_holes(m) && v == #[trigger] holes_sv(m) implies mm
            == m by {
            lemma_listing_len(m.dom());
            let l = listing(m.dom());
            assert(l.len() == n);
            assert(hs =~= l);
            lemma_listing_exists(m.dom());
            assert(mm.dom() =~= m.dom());
            assert forall|h: Hash| #[trigger] mm.contains_key(h) implies mm[h] == m[h] by {
                assert(hs.to_set().contains(h));
                let k = choose|k: int| 0 <= k < hs.len() && hs[k] == h;
                assert(gs[k] == m[hs[k]]);
            }
            assert(mm =~= m);
        }
    }
    Ok(r)
}

/// The `spec_lang`, the field under `key` and the `context` of a goal or definition: the map
/// entries left in `f`, besides its `"type"`.
pub(crate) fn object_fields(f: Fields, key: &'static str, Ghost(kind): Ghost<Seq<char>>) -> (r: Result<
    (String, Vec<u8>, BTreeSet<Hash>),
    Error,
>)
    requires
        f.inv(),
        f.taken@ == 1,
        f.orig@.contains((utf8("type"), text_sv(kind))),
        utf8(key) == utf8("spec") || utf8(key) == utf8("body"),
    ensures
        r matches Ok((s, b, c)) ==> {
            &&& s@.len() > 0
            &&& (sorted_by(f.orig@, entry_lt()) ==> f.orig@ == object_entries(
                (utf8(key), SValue::Bytes(b@)),
                kind,
                c@,
                s@,
            ))
        },
        forall|s: Seq<char>, b: Seq<u8>, c: Set<Hash>|
            f@ == (#[trigger] object_entries((utf8(key), SValue::Bytes(b)), kind, c, s)).remove(1)
                && s.len() > 0 ==> (r matches Ok((x, y, z)) && x@ == s && y@ == b && z@ == c),
{
    let mut f = f;
    let ghost orig = f.orig@;
    let ghost rest = f@;
    let ghost has = exists|t: (Seq<char>, Seq<u8>, Set<Hash>)|
        rest == object_entries((utf8(key), SValue::Bytes(t.1)), kind, t.2, t.0).remove(1) && t.0.len()
            > 0;
    let ghost t0 = choose|t: (Seq<char>, Seq<u8>, Set<Hash>)|
        rest == object_entries((utf8(key), SValue::Bytes(t.1)), kind, t.2, t.0).remove(1) && t.0.len()
            > 0;
    let ghost e0 = object_entries((utf8(key), SValue::Bytes(t0.1)), kind, t0.2, t0.0);
    proof {
        lemma_object_rest((utf8(key), SValue::Bytes(t0.1)), kind, t0.2, t0.0);
        assert forall|s: Seq<char>, b: Seq<u8>, c: Set<Hash>|
            rest == (#[trigger] object_entries((utf8(key), SValue::Bytes(b)), kind, c, s)).remove(1)
                && s.len() > 0 implies has by {
            let t = (s, b, c);
            assert(rest == object_entries((utf8(key), SValue::Bytes(t.1)), kind, t.2, t.0).remove(1));
        }
    }
    let v = f.required("spec_lang")?;
    let ghost sv = view_value(v);
    proof {
        if has {
            assert(f@ == seq![e0[0], e0[2]]);
        }
    }
    let spec_lang = spec_lang(v)?;
    let v = f.required(key)?;
    let ghost bv = view_value(v);
    proof {
        if has {
            assert(f@ == seq![e0[2]]);
        }
    }
    let bytes = wire::to_bytes(v)?;
    let v = f.required("context")?;
    let ghost cv = view_value(v);
    proof {
        if has {
            assert(f@ == Seq::<(Seq<u8>, SValue)>::empty());
        }
    }
    let context = wire::to_hash_set(v)?;
    f.finish()?;
    proof {
        let e = object_entries((utf8(key), SValue::Bytes(bytes@)), kind, context@, spec_lang@);
        assert(orig.len() == 4);
        assert(orig.contains(e[0]));
        assert(orig.contains(e[1]));
        assert(orig.contains(e[2]));
        assert(orig.contains(e[3]));
        if sorted_by(orig, entry_lt()) {
            lemma_object_entries_sorted((utf8(key), SValue::Bytes(bytes@)), kind, context@, spec_lang@);
            lemma_entries_determined(orig, e);
        }
        if has {
            assert(spec_lang@ == t0.0);
            assert(bytes@ == t0.1);
            assert(context@ == t0.2);
            assert forall|s: Seq<char>, b: Seq<u8>, c: Set<Hash>|
                rest == (#[trigger] object_entries((utf8(key), SValue::Bytes(b)), kind, c, s)).remove(1)
                    && s.len() > 0 implies spec_lang@ == s && bytes@ == b && context@ == c by {
                lemma_object_entries_injective(
                    (utf8(key), SValue::Bytes(b)),
                    (utf8(key), SValue::Bytes(t0.1)),
                    kind,
                    c,
                    t0.2,
                    s,
                    t0.0,
                );
            }
        }
    }
    Ok((spec_lang, bytes, context))
}

pub(crate) fn decode_value(bytes: &[u8]) -> (r: Result<Value, Error>)
    ensures
        r matches Ok(v) ==> wf(view_value(v), MAX_DEPTH as nat) && enc(view_value(v)) == bytes@,
        r is Err ==> forall|t: SValue| wf(t, MAX_DEPTH as nat) ==> #[trigger] enc(t) != bytes@,
{
    match cbor::decode(bytes) {
        Some(v) => Ok(v),
        None => Err(Error::NotCanonical),
    }
}

pub(crate) fn spec_lang(value: Value) -> (r: Result<String, Error>)
    ensures
        r matches Ok(s) ==> view_value(value) == text_sv(s@) && s@.len() > 0,
        forall|c: Seq<char>|
            view_value(value) == #[trigger] text_sv(c) && c.len() > 0 ==> (r matches Ok(s) && s@ == c),
{
    let s = wire::to_text(value)?;
    if s.as_str().is_empty() {
        return Err(Error::Invalid("an empty `spec_lang`"));
    }
    Ok(s)
}

// ---------------------------------------------------------------------------------------
// Distinct objects have distinct headers

/// Two different inputs with the same SHA-256 digest.
pub open spec fn sha256_collision(x: Seq<u8>, y: Seq<u8>) -> bool {
    x != y && spec_sha256(x)@ == spec_sha256(y)@
}

/// Whether SHA-256 has a collision. Finding one is believed infeasible, so a theorem that
/// concludes `a == b || sha256_collides()` says that `a` and `b` are equal unless someone holds a
/// SHA-256 collision.
pub open spec fn sha256_collides() -> bool {
    exists|x: Seq<u8>, y: Seq<u8>| #[trigger] sha256_collision(x, y)
}

pub(crate) proof fn lemma_multihash_injective(a: Seq<u8>, b: Seq<u8>)
    ensures
        multihash(a) == multihash(b) ==> a == b,
{
    if multihash(a) == multihash(b) {
        assert(a =~= multihash(a).subrange(2, multihash(a).len() as int));
        assert(b =~= multihash(b).subrange(2, multihash(b).len() as int));
    }
}

/// Equal digests of `x` and `y` mean equal inputs, or a collision.
proof fn lemma_digest_injective(x: Seq<u8>, y: Seq<u8>)
    ensures
        multihash(spec_sha256(x)@) == multihash(spec_sha256(y)@) ==> x == y || sha256_collides(),
{
    lemma_multihash_injective(spec_sha256(x)@, spec_sha256(y)@);
    if x != y && spec_sha256(x)@ == spec_sha256(y)@ {
        assert(sha256_collision(x, y));
    }
}

/// The header of a well-formed object is a well-formed value.
pub proof fn lemma_header_wf(o: SObject)
    requires
        wf_object(o),
    ensures
        wf(SValue::Map(header_entries_of(o)), MAX_DEPTH as nat),
{
    match o {
        SObject::Goal(g) => lemma_object_wf(
            (utf8("spec"), SValue::Bytes(multihash(spec_sha256(g.spec)@))),
            "goal"@,
            g.context,
            g.spec_lang,
            MAX_DEPTH as nat,
        ),
        SObject::Construction(c) => lemma_construction_header_wf(c, MAX_DEPTH as nat),
        SObject::Definition(d) => lemma_object_wf(
            (utf8("body"), SValue::Bytes(multihash(spec_sha256(d.body)@))),
            "definition"@,
            d.context,
            d.spec_lang,
            MAX_DEPTH as nat,
        ),
    }
}

proof fn lemma_goal_headers_injective(x: SGoal, y: SGoal)
    requires
        goal_header_entries(x) == goal_header_entries(y),
    ensures
        x == y || sha256_collides(),
{
    let (fx, fy) = (
        (utf8("spec"), SValue::Bytes(multihash(spec_sha256(x.spec)@))),
        (utf8("spec"), SValue::Bytes(multihash(spec_sha256(y.spec)@))),
    );
    lemma_object_entries_injective(fx, fy, "goal"@, x.context, y.context, x.spec_lang, y.spec_lang);
    lemma_digest_injective(x.spec, y.spec);
}

proof fn lemma_definition_headers_injective(x: SDefinition, y: SDefinition)
    requires
        definition_header_entries(x) == definition_header_entries(y),
    ensures
        x == y || sha256_collides(),
{
    let (fx, fy) = (
        (utf8("body"), SValue::Bytes(multihash(spec_sha256(x.body)@))),
        (utf8("body"), SValue::Bytes(multihash(spec_sha256(y.body)@))),
    );
    lemma_object_entries_injective(
        fx,
        fy,
        "definition"@,
        x.context,
        y.context,
        x.spec_lang,
        y.spec_lang,
    );
    lemma_digest_injective(x.body, y.body);
}

/// Well-formed goals with the same content hash are equal, or SHA-256 has a collision.
pub proof fn lemma_goal_hash_injective(x: SGoal, y: SGoal)
    requires
        wf_goal(x),
        wf_goal(y),
        goal_hash(x) == goal_hash(y),
    ensures
        x == y || sha256_collides(),
{
    let ex = enc(SValue::Map(goal_header_entries(x)));
    let ey = enc(SValue::Map(goal_header_entries(y)));
    if ex != ey {
        assert(sha256_collision(ex, ey));
    } else {
        lemma_header_wf(SObject::Goal(x));
        lemma_header_wf(SObject::Goal(y));
        theorem_injective(SValue::Map(goal_header_entries(x)), SValue::Map(goal_header_entries(y)));
        lemma_goal_headers_injective(x, y);
    }
}

proof fn lemma_construction_headers_injective(x: SConstruction, y: SConstruction)
    requires
        wf_construction(x),
        wf_construction(y),
        construction_header_entries(x) == construction_header_entries(y),
    ensures
        x == y || sha256_collides(),
{
    let (hx, hy) = (construction_header_entries(x), construction_header_entries(y));
    assert(hx[0] == hy[0] && hx[1] == hy[1] && hx[2] == hy[2] && hx[4] == hy[4]);
    lemma_hash_set_sv_injective(x.deps, y.deps);
    lemma_hash_sv_injective(x.goal, y.goal);
    lemma_digest_injective(x.term, y.term);
    lemma_hash_set_sv_injective(x.holes.dom(), y.holes.dom());
    if !sha256_collides() {
        assert forall|h: Hash| #[trigger] x.holes.contains_key(h) implies x.holes[h] == y.holes[h] by {
            assert(y.holes.contains_key(h));
            lemma_goal_hash_injective(x.holes[h], y.holes[h]);
        }
        assert(x.holes =~= y.holes);
    }
}

proof fn lemma_header_entries_injective(a: SObject, b: SObject)
    requires
        wf_object(a),
        wf_object(b),
        header_entries_of(a) == header_entries_of(b),
    ensures
        a == b || sha256_collides(),
{
    let (ha, hb) = (header_entries_of(a), header_entries_of(b));
    lemma_keys();
    match (a, b) {
        (SObject::Goal(x), SObject::Goal(y)) => lemma_goal_headers_injective(x, y),
        (SObject::Construction(x), SObject::Construction(y)) => {
            lemma_construction_headers_injective(x, y)
        },
        (SObject::Definition(x), SObject::Definition(y)) => {
            lemma_definition_headers_injective(x, y)
        },
        (SObject::Goal(_), SObject::Definition(_)) | (SObject::Definition(_), SObject::Goal(_)) => {
            assert(ha[0].0[0] != hb[0].0[0]);
        },
        _ => assert(ha.len() != hb.len()),
    }
}

/// Distinct well-formed objects have distinct headers, unless SHA-256 has a collision: a header
/// holds digests of an object's byte strings and the content hashes of its holes, in place of
/// the byte strings and holes themselves.
pub proof fn theorem_header_injective(a: SObject, b: SObject)
    requires
        wf_object(a),
        wf_object(b),
        enc(SValue::Map(header_entries_of(a))) == enc(SValue::Map(header_entries_of(b))),
    ensures
        a == b || sha256_collides(),
{
    lemma_header_wf(a);
    lemma_header_wf(b);
    theorem_injective(SValue::Map(header_entries_of(a)), SValue::Map(header_entries_of(b)));
    lemma_header_entries_injective(a, b);
}

/// Distinct well-formed objects have distinct content hashes, unless SHA-256 has a collision.
pub proof fn theorem_content_hash_injective(a: SObject, b: SObject)
    requires
        wf_object(a),
        wf_object(b),
        spec_sha256(enc(SValue::Map(header_entries_of(a))))@ == spec_sha256(
            enc(SValue::Map(header_entries_of(b))),
        )@,
    ensures
        a == b || sha256_collides(),
{
    let (ea, eb) = (enc(SValue::Map(header_entries_of(a))), enc(SValue::Map(header_entries_of(b))));
    if ea != eb {
        assert(sha256_collision(ea, eb));
    } else {
        theorem_header_injective(a, b);
    }
}

} // verus!

impl Holes {
    pub fn new() -> Holes {
        Holes::default()
    }

    /// Adds a hole, and returns the content hash by which a term refers to it. Adding a goal
    /// that is already a hole changes nothing.
    pub fn insert(&mut self, goal: Goal) -> Hash {
        let hash = goal.content_hash();
        self.0.insert(hash, goal);
        hash
    }

    pub fn get(&self, hash: &Hash) -> Option<&Goal> {
        self.0.get(hash)
    }

    /// The holes, in ascending order of content hash.
    pub fn iter(&self) -> impl Iterator<Item = (&Hash, &Goal)> {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl FromIterator<Goal> for Holes {
    fn from_iter<I: IntoIterator<Item = Goal>>(goals: I) -> Holes {
        let mut holes = Holes::new();
        for goal in goals {
            holes.insert(goal);
        }
        holes
    }
}
