//! Objects: languages, goals, constructions, definitions and check runs, identified by their
//! content hashes.
//!
//! Verified for `Language`, `Goal`, `Construction`, `Definition`, `CheckRun` and `Object`, with
//! each object compared by its view (`SGoal` and so on):
//!
//! - `decode` never panics. If it returns an object, the bytes are that object's encoding and the
//!   object is well formed.
//! - `decode` returns every well-formed object from its encoding. With the above,
//!   `decode(encode(o))` is `o` for every well-formed `o`, and `encode(decode(b))` is `b` for every
//!   `b` that `decode` accepts.
//! - `content_hash` is the SHA-256 digest of `encode`.
//! - Distinct well-formed objects have distinct content hashes, unless SHA-256 has a collision
//!   (`theorem_content_hash_injective`).
//!
//! An object is well formed if a language's `name` is not empty, every `spec`, `term` and `body`
//! is a form (a map whose `"type"` is a non-empty text string, core.md), and no
//! length reaches 2^64.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::assign_op_pattern,
    clippy::len_zero,
    clippy::manual_ok_err,
    clippy::redundant_as_str,
    clippy::vec_init_then_push
)]

use crate::cbor::spec::SValue;
#[cfg(verus_only)]
use crate::cbor::spec::*;
use crate::cbor::{self, Value};
#[cfg(verus_only)]
use crate::cbor::{theorems::theorem_injective, value::*};
use crate::error::Error;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::hash::{multihash, spec_hash_of};
#[cfg(verus_only)]
use crate::lemmas::*;
#[cfg(verus_only)]
use crate::trusted::spec_sha256;
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, first, lemma_entries_determined, lemma_entry_lt_strict, lemma_link_sv_injective,
    lemma_link_sv_wf, lemma_short_key_lt, lemma_text_sv_injective, lemma_wf_entries_sorted,
    link_sv, text_sv, utf8,
};
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::is_ascii;
#[cfg(verus_only)]
use vstd::utf8::encode_utf8;

verus! {

broadcast use {
    crate::hash::lemma_hash_obeys_cmp,
    crate::hash::lemma_spec_hash_of,
    crate::hash::lemma_hash_view_injective,
    crate::hash::lemma_hash_len,
};

/// A language: how goals are stated in it, and what satisfies them.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Language {
    /// A name for display, such as `lean4`. It carries no meaning.
    pub name: String,
    /// The document that defines the language.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub rules: Vec<u8>,
}

/// What must be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Goal {
    /// The content hash of the language the goal is stated in.
    pub language: Hash,
    /// The specification: a form of the language.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::form"))]
    #[cfg_attr(feature = "tsify", tsify(type = "unknown"))]
    pub spec: Value,
}

/// A proposed solution to a goal, possibly partial. The goals its term links to are its holes.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Construction {
    /// The proposed term: a form of a language.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::form"))]
    #[cfg_attr(feature = "tsify", tsify(type = "unknown"))]
    pub term: Value,
}

/// Anything a goal can refer to without asking for it to be constructed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Definition {
    pub language: Hash,
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::form"))]
    #[cfg_attr(feature = "tsify", tsify(type = "unknown"))]
    pub body: Value,
}

/// What a checker said of a construction against a goal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub enum Verdict {
    Passed,
    Failed,
}

/// One checker's verdict on one construction against one goal, signed by whoever ran the checker.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct CheckRun {
    pub construction: Hash,
    pub goal: Hash,
    /// The content hash of the checker's program.
    pub checker: Hash,
    pub verdict: Verdict,
    /// The signer's key and signatures: `signed/v1` data, which `signed::verify_check_run` reads.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub signed: Vec<u8>,
}

/// Any object: what `fetch` returns, or a message can carry unasked.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(tag = "type", rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(rename = "CronchObject"))]
pub enum Object {
    Language(Language),
    Goal(Goal),
    Construction(Construction),
    Definition(Definition),
    CheckRun(CheckRun),
}

impl Verdict {
    /// The verdict as a check run writes it.
    pub fn as_str(&self) -> (s: &'static str)
        ensures
            s@ == verdict_text(*self),
    {
        match self {
            Verdict::Passed => "passed",
            Verdict::Failed => "failed",
        }
    }
}

pub(crate) fn entry(key: &str, value: Value) -> (r: (Vec<u8>, Value))
    ensures
        r.0@ == utf8(key),
        r.1 == value,
{
    (wire::copy(key.as_bytes()), value)
}

/// A language as a value.
pub struct SLanguage {
    pub name: Seq<char>,
    pub rules: Seq<u8>,
}

/// A goal as a value.
pub struct SGoal {
    pub language: Hash,
    pub spec: SValue,
}

/// A construction as a value.
pub struct SConstruction {
    pub term: SValue,
}

/// A definition as a value.
pub struct SDefinition {
    pub language: Hash,
    pub body: SValue,
}

/// A check run as a value.
pub struct SCheckRun {
    pub construction: Hash,
    pub goal: Hash,
    pub checker: Hash,
    pub verdict: Verdict,
    pub signed: Seq<u8>,
}

/// An object as a value.
pub enum SObject {
    Language(SLanguage),
    Goal(SGoal),
    Construction(SConstruction),
    Definition(SDefinition),
    CheckRun(SCheckRun),
}

impl View for Language {
    type V = SLanguage;

    open spec fn view(&self) -> SLanguage {
        SLanguage { name: self.name@, rules: self.rules@ }
    }
}

impl View for Goal {
    type V = SGoal;

    open spec fn view(&self) -> SGoal {
        SGoal { language: self.language, spec: view_value(self.spec) }
    }
}

impl View for Construction {
    type V = SConstruction;

    open spec fn view(&self) -> SConstruction {
        SConstruction { term: view_value(self.term) }
    }
}

impl View for Definition {
    type V = SDefinition;

    open spec fn view(&self) -> SDefinition {
        SDefinition { language: self.language, body: view_value(self.body) }
    }
}

impl View for CheckRun {
    type V = SCheckRun;

    open spec fn view(&self) -> SCheckRun {
        SCheckRun {
            construction: self.construction,
            goal: self.goal,
            checker: self.checker,
            verdict: self.verdict,
            signed: self.signed@,
        }
    }
}

impl View for Object {
    type V = SObject;

    open spec fn view(&self) -> SObject {
        match self {
            Object::Language(l) => SObject::Language(l@),
            Object::Goal(g) => SObject::Goal(g@),
            Object::Construction(c) => SObject::Construction(c@),
            Object::Definition(d) => SObject::Definition(d@),
            Object::CheckRun(r) => SObject::CheckRun(r@),
        }
    }
}

// ---------------------------------------------------------------------------------------
// Encodings

/// The entries of a language, goal or definition: a first field, `"type"`, and a third field.
pub open spec fn three(a: (Seq<u8>, SValue), kind: Seq<char>, c: (Seq<u8>, SValue)) -> Seq<
    (Seq<u8>, SValue),
> {
    seq![a, (utf8("type"), text_sv(kind)), c]
}

pub open spec fn language_entries(l: SLanguage) -> Seq<(Seq<u8>, SValue)> {
    three(
        (utf8("name"), text_sv(l.name)),
        "language"@,
        (utf8("rules"), SValue::Bytes(l.rules)),
    )
}

pub open spec fn goal_entries(g: SGoal) -> Seq<(Seq<u8>, SValue)> {
    three((utf8("spec"), g.spec), "goal"@, (utf8("language"), link_sv(g.language)))
}

pub open spec fn definition_entries(d: SDefinition) -> Seq<(Seq<u8>, SValue)> {
    three((utf8("body"), d.body), "definition"@, (utf8("language"), link_sv(d.language)))
}

pub open spec fn construction_entries(c: SConstruction) -> Seq<(Seq<u8>, SValue)> {
    seq![(utf8("term"), c.term), (utf8("type"), text_sv("construction"@))]
}

pub open spec fn verdict_text(v: Verdict) -> Seq<char> {
    match v {
        Verdict::Passed => "passed"@,
        Verdict::Failed => "failed"@,
    }
}

/// `six` without `"type"`.
pub open spec fn five(goal: SValue, signed: SValue, checker: SValue, verdict: SValue, construction: SValue) -> Seq<
    (Seq<u8>, SValue),
> {
    seq![
        (utf8("goal"), goal),
        (utf8("signed"), signed),
        (utf8("checker"), checker),
        (utf8("verdict"), verdict),
        (utf8("construction"), construction),
    ]
}

/// The entries of a check run, given the values of its fields other than `"type"`.
pub open spec fn six(goal: SValue, signed: SValue, checker: SValue, verdict: SValue, construction: SValue) -> Seq<
    (Seq<u8>, SValue),
> {
    seq![
        (utf8("goal"), goal),
        (utf8("type"), text_sv("check_run"@)),
        (utf8("signed"), signed),
        (utf8("checker"), checker),
        (utf8("verdict"), verdict),
        (utf8("construction"), construction),
    ]
}

pub open spec fn check_run_entries(r: SCheckRun) -> Seq<(Seq<u8>, SValue)> {
    six(
        link_sv(r.goal),
        SValue::Bytes(r.signed),
        link_sv(r.checker),
        text_sv(verdict_text(r.verdict)),
        link_sv(r.construction),
    )
}

pub open spec fn entries_of(o: SObject) -> Seq<(Seq<u8>, SValue)> {
    match o {
        SObject::Language(l) => language_entries(l),
        SObject::Goal(g) => goal_entries(g),
        SObject::Construction(c) => construction_entries(c),
        SObject::Definition(d) => definition_entries(d),
        SObject::CheckRun(r) => check_run_entries(r),
    }
}

pub open spec fn object_sv(o: SObject) -> SValue {
    SValue::Map(entries_of(o))
}

pub open spec fn goal_sv(g: SGoal) -> SValue {
    object_sv(SObject::Goal(g))
}

pub open spec fn construction_sv(c: SConstruction) -> SValue {
    object_sv(SObject::Construction(c))
}

pub open spec fn kind_of(o: SObject) -> Seq<char> {
    match o {
        SObject::Language(_) => "language"@,
        SObject::Goal(_) => "goal"@,
        SObject::Construction(_) => "construction"@,
        SObject::Definition(_) => "definition"@,
        SObject::CheckRun(_) => "check_run"@,
    }
}

/// The digest of an object's content hash: SHA-256 of its encoding.
pub open spec fn object_hash(o: SObject) -> Seq<u8> {
    spec_sha256(enc(object_sv(o)))@
}

pub open spec fn goal_hash(g: SGoal) -> Seq<u8> {
    object_hash(SObject::Goal(g))
}

// ---------------------------------------------------------------------------------------
// Well-formed objects

/// A form: a map with a `"type"` whose value is a non-empty text string.
pub open spec fn is_form(v: SValue) -> bool {
    &&& v is Map
    &&& exists|i: int|
        0 <= i < v->Map_0.len() && #[trigger] v->Map_0[i].0 == utf8("type") && v->Map_0[i].1 is Text
            && v->Map_0[i].1->Text_0.len() > 0
}

/// A form, nested no deeper than the field of an object can hold.
pub open spec fn wf_form(v: SValue) -> bool {
    is_form(v) && wf(v, (MAX_DEPTH - 1) as nat)
}

pub open spec fn wf_language(l: SLanguage) -> bool {
    &&& l.name.len() > 0
    &&& encode_utf8(l.name).len() < limit()
    &&& l.rules.len() < limit()
}

pub open spec fn wf_goal(g: SGoal) -> bool {
    wf_form(g.spec)
}

pub open spec fn wf_construction(c: SConstruction) -> bool {
    wf_form(c.term)
}

pub open spec fn wf_definition(d: SDefinition) -> bool {
    wf_form(d.body)
}

pub open spec fn wf_check_run(r: SCheckRun) -> bool {
    r.signed.len() < limit()
}

pub open spec fn wf_object(o: SObject) -> bool {
    match o {
        SObject::Language(l) => wf_language(l),
        SObject::Goal(g) => wf_goal(g),
        SObject::Construction(c) => wf_construction(c),
        SObject::Definition(d) => wf_definition(d),
        SObject::CheckRun(r) => wf_check_run(r),
    }
}

// ---------------------------------------------------------------------------------------
// Keys and their order

pub(crate) proof fn lemma_keys()
    ensures
        utf8("name") == seq![110u8, 97, 109, 101],
        utf8("type") == seq![116u8, 121, 112, 101],
        utf8("rules") == seq![114u8, 117, 108, 101, 115],
        utf8("spec") == seq![115u8, 112, 101, 99],
        utf8("body") == seq![98u8, 111, 100, 121],
        utf8("term") == seq![116u8, 101, 114, 109],
        utf8("language") == seq![108u8, 97, 110, 103, 117, 97, 103, 101],
        utf8("goal") == seq![103u8, 111, 97, 108],
        utf8("definition") == seq![100u8, 101, 102, 105, 110, 105, 116, 105, 111, 110],
        utf8("construction") == seq![99u8, 111, 110, 115, 116, 114, 117, 99, 116, 105, 111, 110],
        utf8("signed") == seq![115u8, 105, 103, 110, 101, 100],
        utf8("checker") == seq![99u8, 104, 101, 99, 107, 101, 114],
        utf8("verdict") == seq![118u8, 101, 114, 100, 105, 99, 116],
        utf8("check_run") == seq![99u8, 104, 101, 99, 107, 95, 114, 117, 110],
        utf8("passed") == seq![112u8, 97, 115, 115, 101, 100],
        utf8("failed") == seq![102u8, 97, 105, 108, 101, 100],
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("name");
    reveal_strlit("type");
    reveal_strlit("rules");
    reveal_strlit("spec");
    reveal_strlit("body");
    reveal_strlit("term");
    reveal_strlit("language");
    reveal_strlit("goal");
    reveal_strlit("definition");
    reveal_strlit("construction");
    reveal_strlit("signed");
    reveal_strlit("checker");
    reveal_strlit("verdict");
    reveal_strlit("check_run");
    reveal_strlit("passed");
    reveal_strlit("failed");
    assert(is_ascii("signed"));
    assert(is_ascii("checker"));
    assert(is_ascii("verdict"));
    assert(is_ascii("check_run"));
    assert(is_ascii("passed"));
    assert(is_ascii("failed"));
    assert(utf8("signed") =~= seq![115u8, 105, 103, 110, 101, 100]);
    assert(utf8("checker") =~= seq![99u8, 104, 101, 99, 107, 101, 114]);
    assert(utf8("verdict") =~= seq![118u8, 101, 114, 100, 105, 99, 116]);
    assert(utf8("check_run") =~= seq![99u8, 104, 101, 99, 107, 95, 114, 117, 110]);
    assert(utf8("passed") =~= seq![112u8, 97, 115, 115, 101, 100]);
    assert(utf8("failed") =~= seq![102u8, 97, 105, 108, 101, 100]);
    assert(is_ascii("name"));
    assert(is_ascii("type"));
    assert(is_ascii("rules"));
    assert(is_ascii("spec"));
    assert(is_ascii("body"));
    assert(is_ascii("term"));
    assert(is_ascii("language"));
    assert(is_ascii("goal"));
    assert(is_ascii("definition"));
    assert(is_ascii("construction"));
    assert(utf8("name") =~= seq![110u8, 97, 109, 101]);
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("rules") =~= seq![114u8, 117, 108, 101, 115]);
    assert(utf8("spec") =~= seq![115u8, 112, 101, 99]);
    assert(utf8("body") =~= seq![98u8, 111, 100, 121]);
    assert(utf8("term") =~= seq![116u8, 101, 114, 109]);
    assert(utf8("language") =~= seq![108u8, 97, 110, 103, 117, 97, 103, 101]);
    assert(utf8("goal") =~= seq![103u8, 111, 97, 108]);
    assert(utf8("definition") =~= seq![100u8, 101, 102, 105, 110, 105, 116, 105, 111, 110]);
    assert(utf8("construction") =~= seq![99u8, 111, 110, 115, 116, 114, 117, 99, 116, 105, 111, 110]);
}

/// The keys of a three-field object: a four-byte first key before `"type"`, and a longer third.
pub open spec fn three_keys(a: Seq<u8>, c: Seq<u8>) -> bool {
    ||| a == utf8("name") && c == utf8("rules")
    ||| a == utf8("spec") && c == utf8("language")
    ||| a == utf8("body") && c == utf8("language")
}

proof fn lemma_three_keys(a: Seq<u8>, c: Seq<u8>)
    requires
        three_keys(a, c),
    ensures
        crate::cbor::spec::key_lt(a, utf8("type")),
        crate::cbor::spec::key_lt(utf8("type"), c),
        wf_text(a),
        wf_text(utf8("type")),
        wf_text(c),
        a != utf8("type"),
        c != utf8("type"),
        a != c,
{
    lemma_keys();
    lemma_short_key_lt(a, utf8("type"));
    lemma_short_key_lt(utf8("type"), c);
    lemma_encode_utf8_valid("name"@);
    lemma_encode_utf8_valid("type"@);
    lemma_encode_utf8_valid("rules"@);
    lemma_encode_utf8_valid("spec"@);
    lemma_encode_utf8_valid("body"@);
    lemma_encode_utf8_valid("language"@);
    assert(a[0] != 116u8);
}

proof fn lemma_kinds()
    ensures
        encode_utf8("language"@) == utf8("language"),
        encode_utf8("goal"@) == utf8("goal"),
        encode_utf8("definition"@) == utf8("definition"),
        encode_utf8("construction"@) == utf8("construction"),
        "language"@ != "goal"@,
        "language"@ != "construction"@,
        "language"@ != "definition"@,
        "goal"@ != "construction"@,
        "goal"@ != "definition"@,
        "construction"@ != "definition"@,
        encode_utf8("check_run"@) == utf8("check_run"),
        "check_run"@ != "language"@,
        "check_run"@ != "goal"@,
        "check_run"@ != "construction"@,
        "check_run"@ != "definition"@,
        wf_text(utf8("check_run")),
        encode_utf8("passed"@) == utf8("passed"),
        encode_utf8("failed"@) == utf8("failed"),
        "passed"@ != "failed"@,
        wf_text(utf8("passed")),
        wf_text(utf8("failed")),
        wf_text(utf8("language")),
        wf_text(utf8("goal")),
        wf_text(utf8("definition")),
        wf_text(utf8("construction")),
{
    lemma_keys();
    lemma_encode_utf8_valid("language"@);
    lemma_encode_utf8_valid("goal"@);
    lemma_encode_utf8_valid("definition"@);
    lemma_encode_utf8_valid("construction"@);
    assert(utf8("language").len() != utf8("goal").len());
    assert(utf8("language").len() != utf8("construction").len());
    assert(utf8("language").len() != utf8("definition").len());
    assert(utf8("goal").len() != utf8("construction").len());
    assert(utf8("goal").len() != utf8("definition").len());
    assert(utf8("construction").len() != utf8("definition").len());
    lemma_encode_utf8_valid("check_run"@);
    lemma_encode_utf8_valid("passed"@);
    lemma_encode_utf8_valid("failed"@);
    assert(utf8("check_run").len() != utf8("language").len());
    assert(utf8("check_run").len() != utf8("goal").len());
    assert(utf8("check_run").len() != utf8("construction").len());
    assert(utf8("check_run").len() != utf8("definition").len());
    assert(utf8("passed")[0] != utf8("failed")[0]);
}

proof fn lemma_check_run_keys()
    ensures
        crate::cbor::spec::key_lt(utf8("goal"), utf8("type")),
        crate::cbor::spec::key_lt(utf8("type"), utf8("signed")),
        crate::cbor::spec::key_lt(utf8("signed"), utf8("checker")),
        crate::cbor::spec::key_lt(utf8("checker"), utf8("verdict")),
        crate::cbor::spec::key_lt(utf8("verdict"), utf8("construction")),
        wf_text(utf8("goal")),
        wf_text(utf8("type")),
        wf_text(utf8("signed")),
        wf_text(utf8("checker")),
        wf_text(utf8("verdict")),
        wf_text(utf8("construction")),
        utf8("goal") != utf8("type"),
{
    lemma_keys();
    lemma_short_key_lt(utf8("goal"), utf8("type"));
    lemma_short_key_lt(utf8("type"), utf8("signed"));
    lemma_short_key_lt(utf8("signed"), utf8("checker"));
    lemma_short_key_lt(utf8("checker"), utf8("verdict"));
    lemma_short_key_lt(utf8("verdict"), utf8("construction"));
    lemma_encode_utf8_valid("goal"@);
    lemma_encode_utf8_valid("type"@);
    lemma_encode_utf8_valid("signed"@);
    lemma_encode_utf8_valid("checker"@);
    lemma_encode_utf8_valid("verdict"@);
    lemma_encode_utf8_valid("construction"@);
    assert(utf8("goal")[0] == 103u8 && utf8("type")[0] == 116u8);
    assert(seq_lt(utf8("goal"), utf8("type")));
    assert(utf8("checker")[0] == 99u8 && utf8("verdict")[0] == 118u8);
    assert(seq_lt(utf8("checker"), utf8("verdict")));
}

proof fn lemma_wf_entries_6(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        es.len() == 6,
    ensures
        wf_entries(es, d) == {
            &&& wf_text(es[0].0) && wf(es[0].1, d)
            &&& wf_text(es[1].0) && wf(es[1].1, d)
            &&& wf_text(es[2].0) && wf(es[2].1, d)
            &&& wf_text(es[3].0) && wf(es[3].1, d)
            &&& wf_text(es[4].0) && wf(es[4].1, d)
            &&& wf_text(es[5].0) && wf(es[5].1, d)
            &&& key_lt(es[0].0, es[1].0) && key_lt(es[1].0, es[2].0) && key_lt(es[2].0, es[3].0)
            &&& key_lt(es[3].0, es[4].0) && key_lt(es[4].0, es[5].0)
        },
{
    let e1 = es.drop_first();
    let e2 = e1.drop_first();
    let e3 = e2.drop_first();
    assert(e1[0] == es[1] && e1[1] == es[2] && e1[2] == es[3] && e1[3] == es[4] && e1[4] == es[5]);
    assert(e2[0] == es[2] && e2[1] == es[3] && e2[2] == es[4] && e2[3] == es[5]);
    assert(e3[0] == es[3] && e3[1] == es[4] && e3[2] == es[5]);
    lemma_wf_entries_3(e3, d);
    assert(wf_entries(e2, d) == (wf_text(es[2].0) && wf(es[2].1, d) && key_lt(es[2].0, es[3].0)
        && wf_entries(e3, d)));
    assert(wf_entries(e1, d) == (wf_text(es[1].0) && wf(es[1].1, d) && key_lt(es[1].0, es[2].0)
        && wf_entries(e2, d)));
}

proof fn lemma_wf_entries_3(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        es.len() == 3,
    ensures
        wf_entries(es, d) == {
            &&& wf_text(es[0].0) && wf(es[0].1, d)
            &&& wf_text(es[1].0) && wf(es[1].1, d)
            &&& wf_text(es[2].0) && wf(es[2].1, d)
            &&& key_lt(es[0].0, es[1].0) && key_lt(es[1].0, es[2].0)
        },
{
    let e1 = es.drop_first();
    let e2 = e1.drop_first();
    let e3 = e2.drop_first();
    assert(e1[0] == es[1] && e1[1] == es[2] && e2[0] == es[2]);
    assert(e3.len() == 0);
    assert(wf_entries(e3, d));
    assert(wf_entries(e2, d) == (wf_text(es[2].0) && wf(es[2].1, d)));
    assert(wf_entries(e1, d) == (wf_text(es[1].0) && wf(es[1].1, d) && key_lt(es[1].0, es[2].0)
        && wf_entries(e2, d)));
}

proof fn lemma_wf_entries_2(es: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        es.len() == 2,
    ensures
        wf_entries(es, d) == {
            &&& wf_text(es[0].0) && wf(es[0].1, d)
            &&& wf_text(es[1].0) && wf(es[1].1, d)
            &&& key_lt(es[0].0, es[1].0)
        },
{
    let e1 = es.drop_first();
    let e2 = e1.drop_first();
    assert(e1[0] == es[1]);
    assert(e2.len() == 0);
    assert(wf_entries(e2, d));
    assert(wf_entries(e1, d) == (wf_text(es[1].0) && wf(es[1].1, d)));
}

proof fn lemma_construction_keys()
    ensures
        crate::cbor::spec::key_lt(utf8("term"), utf8("type")),
        wf_text(utf8("term")),
        wf_text(utf8("type")),
        utf8("term") != utf8("type"),
{
    lemma_keys();
    lemma_short_key_lt(utf8("term"), utf8("type"));
    lemma_encode_utf8_valid("term"@);
    lemma_encode_utf8_valid("type"@);
    let a = utf8("term");
    let b = utf8("type");
    assert(a.drop_first() =~= seq![101u8, 114, 109]);
    assert(b.drop_first() =~= seq![121u8, 112, 101]);
    assert(seq_lt(a.drop_first(), b.drop_first()));
    assert(seq_lt(a, b));
}

/// What decoding checks beyond the CBOR profile: a language's name is not empty, and every
/// `spec`, `term` and `body` is a form.
pub open spec fn shaped(o: SObject) -> bool {
    match o {
        SObject::Language(l) => l.name.len() > 0,
        SObject::Goal(g) => is_form(g.spec),
        SObject::Construction(c) => is_form(c.term),
        SObject::Definition(d) => is_form(d.body),
        SObject::CheckRun(_) => true,
    }
}

/// A well-formed object's value is well formed, and a well-formed value of a shaped object is a
/// well-formed object.
proof fn lemma_object_wf(o: SObject)
    ensures
        wf_object(o) ==> shaped(o) && wf(object_sv(o), MAX_DEPTH as nat),
        shaped(o) && wf(object_sv(o), MAX_DEPTH as nat) ==> wf_object(o),
{
    lemma_kinds();
    let d = (MAX_DEPTH - 1) as nat;
    let es = entries_of(o);
    match o {
        SObject::Language(l) => {
            lemma_three_keys(utf8("name"), utf8("rules"));
            lemma_encode_utf8_valid(l.name);
            lemma_wf_entries_3(es, d);
        },
        SObject::Goal(g) => {
            lemma_three_keys(utf8("spec"), utf8("language"));
            lemma_link_sv_wf(g.language);
            lemma_wf_entries_3(es, d);
        },
        SObject::Definition(x) => {
            lemma_three_keys(utf8("body"), utf8("language"));
            lemma_link_sv_wf(x.language);
            lemma_wf_entries_3(es, d);
        },
        SObject::Construction(c) => {
            lemma_construction_keys();
            lemma_wf_entries_2(es, d);
        },
        SObject::CheckRun(r) => {
            lemma_check_run_keys();
            lemma_link_sv_wf(r.goal);
            lemma_link_sv_wf(r.checker);
            lemma_link_sv_wf(r.construction);
            lemma_encode_utf8_valid(verdict_text(r.verdict));
            lemma_wf_entries_6(es, d);
        },
    }
}

/// Where `"type"` is among an object's entries.
pub open spec fn type_index(o: SObject) -> int {
    match o {
        SObject::Construction(_) => 1,
        _ => 1,
    }
}

proof fn lemma_type_entry(o: SObject)
    ensures
        first(entries_of(o), utf8("type"), 1),
        entries_of(o)[1].1 == text_sv(kind_of(o)),
{
    match o {
        SObject::Language(_) => lemma_three_keys(utf8("name"), utf8("rules")),
        SObject::Goal(_) => lemma_three_keys(utf8("spec"), utf8("language")),
        SObject::Definition(_) => lemma_three_keys(utf8("body"), utf8("language")),
        SObject::Construction(_) => lemma_construction_keys(),
        SObject::CheckRun(_) => lemma_check_run_keys(),
    }
}

// ---------------------------------------------------------------------------------------
// Reading fields

/// The first and third fields of a three-field object, once its `"type"` is taken.
fn three_fields(f: Fields, ka: &'static str, kc: &'static str, Ghost(kind): Ghost<Seq<char>>) -> (r:
    Result<(Value, Value), Error>)
    requires
        f.inv(),
        f.taken@ == 1,
        f.orig@.contains((utf8("type"), text_sv(kind))),
        three_keys(utf8(ka), utf8(kc)),
    ensures
        r matches Ok((a, c)) ==> (sorted_by(f.orig@, entry_lt()) ==> f.orig@ == three(
            (utf8(ka), view_value(a)),
            kind,
            (utf8(kc), view_value(c)),
        )),
        forall|x: SValue, y: SValue|
            f@ == (#[trigger] three((utf8(ka), x), kind, (utf8(kc), y))).remove(1) ==> (r matches Ok(
                (a, c),
            ) && view_value(a) == x && view_value(c) == y),
{
    proof {
        lemma_three_keys(utf8(ka), utf8(kc));
    }
    let mut f = f;
    let ghost orig = f.orig@;
    let ghost rest = f@;
    proof {
        assert forall|x: SValue, y: SValue|
            rest == (#[trigger] three((utf8(ka), x), kind, (utf8(kc), y))).remove(1) implies first(
            rest,
            utf8(ka),
            0,
        ) && rest[0].1 == x by {
            assert(three((utf8(ka), x), kind, (utf8(kc), y)).remove(1) =~= seq![(utf8(ka), x), (utf8(kc), y)]);
        }
    }
    let a = f.required(ka)?;
    let ghost rest2 = f@;
    proof {
        assert forall|x: SValue, y: SValue|
            rest == (#[trigger] three((utf8(ka), x), kind, (utf8(kc), y))).remove(1) implies first(
            rest2,
            utf8(kc),
            0,
        ) && rest2[0].1 == y && rest2.remove(0).len() == 0 by {
            assert(three((utf8(ka), x), kind, (utf8(kc), y)).remove(1) =~= seq![(utf8(ka), x), (utf8(kc), y)]);
            assert(seq![(utf8(ka), x), (utf8(kc), y)].remove(0) =~= seq![(utf8(kc), y)]);
        }
    }
    let c = f.required(kc)?;
    f.finish()?;
    proof {
        let e = three((utf8(ka), view_value(a)), kind, (utf8(kc), view_value(c)));
        assert(orig.len() == 3);
        assert(orig.contains(e[0]));
        assert(orig.contains(e[1]));
        assert(orig.contains(e[2]));
        if sorted_by(orig, entry_lt()) {
            lemma_entry_lt_strict();
            assert forall|i: int| 0 <= i < e.len() - 1 implies #[trigger] entry_lt()(e[i], e[i + 1]) by {}
            lemma_sorted_by_chain(e, entry_lt());
            lemma_entries_determined(orig, e);
        }
    }
    Ok((a, c))
}

/// The fields of a check run other than `"type"`, in the order of `six`.
fn check_run_fields(f: Fields) -> (r: Result<(Value, Value, Value, Value, Value), Error>)
    requires
        f.inv(),
        f.taken@ == 1,
        f.orig@.contains((utf8("type"), text_sv("check_run"@))),
    ensures
        r matches Ok((g, s, k, v, c)) ==> (sorted_by(f.orig@, entry_lt()) ==> f.orig@ == six(
            view_value(g),
            view_value(s),
            view_value(k),
            view_value(v),
            view_value(c),
        )),
        forall|g: SValue, s: SValue, k: SValue, v: SValue, c: SValue|
            f@ == (#[trigger] six(g, s, k, v, c)).remove(1) ==> (r matches Ok((a, b, x, y, z))
                && view_value(a) == g && view_value(b) == s && view_value(x) == k && view_value(y)
                == v && view_value(z) == c),
{
    proof {
        lemma_check_run_keys();
    }
    let mut f = f;
    let ghost orig = f.orig@;
    let ghost r0 = f@;
    proof {
        assert forall|g: SValue, s: SValue, k: SValue, v: SValue, c: SValue|
            r0 == (#[trigger] six(g, s, k, v, c)).remove(1) implies first(r0, utf8("goal"), 0)
            && r0 =~= five(g, s, k, v, c) by {
            assert(six(g, s, k, v, c).remove(1) =~= five(g, s, k, v, c));
        }
    }
    let a = f.required("goal")?;
    let ghost r1 = f@;
    proof {
        assert forall|g: SValue, s: SValue, k: SValue, v: SValue, c: SValue|
            r0 == (#[trigger] six(g, s, k, v, c)).remove(1) implies first(r1, utf8("signed"), 0)
            && r1 =~= five(g, s, k, v, c).skip(1) by {
            assert(first(r0, utf8("goal"), 0));
            assert(r0 =~= five(g, s, k, v, c));
            assert(r0.remove(0) =~= five(g, s, k, v, c).skip(1));
        }
    }
    let b = f.required("signed")?;
    let ghost r2 = f@;
    proof {
        assert forall|g: SValue, s: SValue, k: SValue, v: SValue, c: SValue|
            r0 == (#[trigger] six(g, s, k, v, c)).remove(1) implies first(r2, utf8("checker"), 0)
            && r2 =~= five(g, s, k, v, c).skip(2) by {
            assert(first(r1, utf8("signed"), 0));
            assert(r1 =~= five(g, s, k, v, c).skip(1));
            assert(r1.remove(0) =~= five(g, s, k, v, c).skip(2));
        }
    }
    let x = f.required("checker")?;
    let ghost r3 = f@;
    proof {
        assert forall|g: SValue, s: SValue, k: SValue, v: SValue, c: SValue|
            r0 == (#[trigger] six(g, s, k, v, c)).remove(1) implies first(r3, utf8("verdict"), 0)
            && r3 =~= five(g, s, k, v, c).skip(3) by {
            assert(first(r2, utf8("checker"), 0));
            assert(r2 =~= five(g, s, k, v, c).skip(2));
            assert(r2.remove(0) =~= five(g, s, k, v, c).skip(3));
        }
    }
    let y = f.required("verdict")?;
    let ghost r4 = f@;
    proof {
        assert forall|g: SValue, s: SValue, k: SValue, v: SValue, c: SValue|
            r0 == (#[trigger] six(g, s, k, v, c)).remove(1) implies first(
            r4,
            utf8("construction"),
            0,
        ) && r4 =~= five(g, s, k, v, c).skip(4) && r4.remove(0).len() == 0 by {
            assert(first(r3, utf8("verdict"), 0));
            assert(r3 =~= five(g, s, k, v, c).skip(3));
            assert(r3.remove(0) =~= five(g, s, k, v, c).skip(4));
        }
    }
    let z = f.required("construction")?;
    f.finish()?;
    proof {
        let e = six(view_value(a), view_value(b), view_value(x), view_value(y), view_value(z));
        assert(orig.len() == 6);
        assert(orig.contains(e[0]));
        assert(orig.contains(e[1]));
        assert(orig.contains(e[2]));
        assert(orig.contains(e[3]));
        assert(orig.contains(e[4]));
        assert(orig.contains(e[5]));
        if sorted_by(orig, entry_lt()) {
            lemma_entry_lt_strict();
            assert(entry_lt()(e[0], e[1]));
            assert(entry_lt()(e[1], e[2]));
            assert(entry_lt()(e[2], e[3]));
            assert(entry_lt()(e[3], e[4]));
            assert(entry_lt()(e[4], e[5]));
            assert forall|i: int| 0 <= i < e.len() - 1 implies #[trigger] entry_lt()(e[i], e[i + 1]) by {}
            lemma_sorted_by_chain(e, entry_lt());
            lemma_entries_determined(orig, e);
        }
    }
    Ok((a, b, x, y, z))
}

fn to_verdict(value: Value) -> (r: Result<Verdict, Error>)
    ensures
        r matches Ok(v) ==> view_value(value) == text_sv(verdict_text(v)),
        forall|v: Verdict|
            view_value(value) == #[trigger] text_sv(verdict_text(v)) ==> r == Ok::<Verdict, Error>(v),
{
    proof {
        lemma_kinds();
    }
    let s = wire::to_text(value)?;
    if wire::str_eq(s.as_str(), "passed") {
        return Ok(Verdict::Passed);
    }
    if wire::str_eq(s.as_str(), "failed") {
        return Ok(Verdict::Failed);
    }
    Err(Error::Invalid("a verdict is `passed` or `failed`"))
}

/// Whether `value` is a form: a map with a non-empty text `"type"`.
fn check_form(value: &Value) -> (r: bool)
    ensures
        r == is_form(view_value(*value)),
{
    proof {
        lemma_keys();
    }
    match value {
        Value::Map(entries) => {
            proof {
                lemma_view_entries_index(entries@);
            }
            let ghost es = view_entries(entries@);
            let mut i: usize = 0;
            while i < entries.len()
                invariant
                    i <= entries.len(),
                    es == view_entries(entries@),
                    es.len() == entries.len(),
                    view_value(*value) == SValue::Map(es),
                    forall|j: int|
                        0 <= j < entries.len() ==> #[trigger] es[j] == (
                            entries@[j].0@,
                            view_value(entries@[j].1),
                        ),
                    forall|j: int|
                        0 <= j < i ==> !(#[trigger] es[j].0 == utf8("type") && es[j].1 is Text
                            && es[j].1->Text_0.len() > 0),
                decreases entries.len() - i,
            {
                let (k, v) = &entries[i];
                if wire::bytes_eq(k.as_slice(), "type".as_bytes()) {
                    if let Value::Text(t) = v {
                        if t.len() > 0 {
                            assert(es[i as int].0 == utf8("type"));
                            return true;
                        }
                    }
                }
                i = i + 1;
            }
            false
        },
        _ => false,
    }
}

fn to_form(value: Value) -> (r: Result<Value, Error>)
    ensures
        r matches Ok(v) ==> v == value && is_form(view_value(v)),
        is_form(view_value(value)) ==> r is Ok,
{
    if check_form(&value) {
        Ok(value)
    } else {
        Err(Error::Invalid("a form is a map with a non-empty text `type`"))
    }
}

fn to_name(value: Value) -> (r: Result<String, Error>)
    ensures
        r matches Ok(s) ==> view_value(value) == text_sv(s@) && s@.len() > 0,
        forall|c: Seq<char>|
            view_value(value) == #[trigger] text_sv(c) && c.len() > 0 ==> (r matches Ok(s) && s@ == c),
{
    let s = wire::to_text(value)?;
    if s.as_str().is_empty() {
        return Err(Error::Invalid("an empty `name`"));
    }
    Ok(s)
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

// ---------------------------------------------------------------------------------------
// The objects

impl Object {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(object_sv(self@)),
    {
        cbor::encode(&self.to_value())
    }

    /// The content hash: the SHA-256 digest of the encoding.
    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h@ == object_hash(self@),
            h == hash_of(self@),
    {
        let h = Hash::of(self.encode().as_slice());
        proof {
            assert(h@ == hash_of(self@)@);
        }
        h
    }

    pub fn decode(bytes: &[u8]) -> (r: Result<Object, Error>)
        ensures
            r matches Ok(o) ==> wf_object(o@) && bytes@ == enc(object_sv(o@)),
            forall|o: SObject|
                wf_object(o) && bytes@ == #[trigger] enc(object_sv(o)) ==> (r matches Ok(x) && x@
                    == o),
    {
        proof {
            assert forall|o: SObject| wf_object(o) implies wf(#[trigger] object_sv(o), MAX_DEPTH as nat) by {
                lemma_object_wf(o);
            }
        }
        let value = decode_value(bytes)?;
        let ghost v = view_value(value);
        proof {
            assert forall|o: SObject| wf_object(o) && bytes@ == #[trigger] enc(object_sv(o)) implies v
                == object_sv(o) && first(entries_of(o), utf8("type"), 1) && entries_of(o)[1].1
                == text_sv(kind_of(o)) by {
                lemma_object_wf(o);
                theorem_injective(v, object_sv(o));
                lemma_type_entry(o);
            }
        }
        let r = Object::from_value(value);
        proof {
            if r is Ok {
                let o = r->Ok_0;
                lemma_object_wf(o@);
            }
        }
        r
    }

    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == object_sv(self@),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        match self {
            Object::Language(l) => {
                entries.push(entry("name", wire::text(l.name.as_str())));
                entries.push(entry("type", wire::text("language")));
                entries.push(entry("rules", wire::bytes(l.rules.as_slice())));
            },
            Object::Goal(g) => {
                entries.push(entry("spec", wire::clone_value(&g.spec)));
                entries.push(entry("type", wire::text("goal")));
                entries.push(entry("language", wire::link(&g.language)));
            },
            Object::Construction(c) => {
                entries.push(entry("term", wire::clone_value(&c.term)));
                entries.push(entry("type", wire::text("construction")));
            },
            Object::Definition(d) => {
                entries.push(entry("body", wire::clone_value(&d.body)));
                entries.push(entry("type", wire::text("definition")));
                entries.push(entry("language", wire::link(&d.language)));
            },
            Object::CheckRun(r) => {
                entries.push(entry("goal", wire::link(&r.goal)));
                entries.push(entry("type", wire::text("check_run")));
                entries.push(entry("signed", wire::bytes(r.signed.as_slice())));
                entries.push(entry("checker", wire::link(&r.checker)));
                entries.push(entry("verdict", wire::text(r.verdict.as_str())));
                entries.push(entry("construction", wire::link(&r.construction)));
            },
        }
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= entries_of(self@));
        }
        Value::Map(entries)
    }

    /// The object a decoded value holds.
    pub(crate) fn from_value(value: Value) -> (r: Result<Object, Error>)
        ensures
            r matches Ok(o) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> view_value(value) == object_sv(o@),
            r matches Ok(o) ==> (wf(view_value(value), MAX_DEPTH as nat) ==> wf_object(o@)),
            forall|o: SObject|
                wf_object(o) && view_value(value) == #[trigger] object_sv(o) ==> (r matches Ok(x)
                    && x@ == o),
    {
        let ghost v = view_value(value);
        proof {
            assert forall|o: SObject| v == #[trigger] object_sv(o) implies first(
                entries_of(o),
                utf8("type"),
                1,
            ) && entries_of(o)[1].1 == text_sv(kind_of(o)) by {
                lemma_type_entry(o);
            }
        }
        let (kind, fields) = Fields::any(value)?;
        let ghost orig = fields.orig@;
        let r = Object::from_kind(kind.as_str(), fields);
        proof {
            if r is Ok {
                let o = r->Ok_0;
                assert forall|d: nat| #[trigger] wf(v, d) implies v == object_sv(o@) by {
                    lemma_wf_entries_sorted(orig, (d - 1) as nat);
                }
                if wf(v, MAX_DEPTH as nat) {
                    lemma_wf_entries_sorted(orig, (MAX_DEPTH - 1) as nat);
                    lemma_object_wf(o@);
                }
            }
            assert forall|o: SObject| wf_object(o) && v == #[trigger] object_sv(o) implies (r matches Ok(
                x,
            ) && x@ == o) by {
                assert(kind@ == kind_of(o));
                assert(fields.orig@ == entries_of(o));
            }
        }
        r
    }

    /// The object of this kind, read from a message's fields.
    pub(crate) fn from_message_fields(kind: &str, fields: Fields) -> (r: Result<Object, Error>)
        requires
            fields.inv(),
            fields.taken@ == 1,
            fields.orig@.contains((utf8("type"), text_sv(kind@))),
        ensures
            r matches Ok(o) ==> forall|d: nat| #[trigger]
                wf(SValue::Map(fields.orig@), d) ==> SValue::Map(fields.orig@) == object_sv(o@),
    {
        let ghost orig = fields.orig@;
        let r = Object::from_kind(kind, fields);
        proof {
            if r is Ok {
                assert forall|d: nat| #[trigger] wf(SValue::Map(orig), d) implies SValue::Map(orig)
                    == object_sv(r->Ok_0@) by {
                    lemma_wf_entries_sorted(orig, (d - 1) as nat);
                }
            }
        }
        r
    }

    /// The object of this kind.
    pub(crate) fn from_kind(kind: &str, fields: Fields) -> (r: Result<Object, Error>)
        requires
            fields.inv(),
            fields.taken@ == 1,
            fields.orig@.contains((utf8("type"), text_sv(kind@))),
        ensures
            r matches Ok(o) ==> shaped(o@),
            r matches Ok(o) ==> (sorted_by(fields.orig@, entry_lt()) ==> fields.orig@ == entries_of(
                o@,
            )),
            forall|o: SObject|
                wf_object(o) && kind@ == kind_of(o) && fields@ == (#[trigger] entries_of(o)).remove(
                    1,
                ) ==> (r matches Ok(x) && x@ == o),
    {
        proof {
            lemma_kinds();
            lemma_keys();
        }
        let ghost rest = fields@;
        if wire::str_eq(kind, "language") {
            let (a, c) = three_fields(fields, "name", "rules", Ghost("language"@))?;
            let name = to_name(a)?;
            let rules = wire::to_bytes(c)?;
            return Ok(Object::Language(Language { name, rules }));
        }
        if wire::str_eq(kind, "goal") {
            let (a, c) = three_fields(fields, "spec", "language", Ghost("goal"@))?;
            let spec = to_form(a)?;
            let language = wire::to_link(&c)?;
            return Ok(Object::Goal(Goal { language, spec }));
        }
        if wire::str_eq(kind, "definition") {
            let (a, c) = three_fields(fields, "body", "language", Ghost("definition"@))?;
            let body = to_form(a)?;
            let language = wire::to_link(&c)?;
            return Ok(Object::Definition(Definition { language, body }));
        }
        if wire::str_eq(kind, "construction") {
            let mut f = fields;
            proof {
                lemma_construction_keys();
                assert forall|o: SObject|
                    wf_object(o) && kind@ == kind_of(o) && rest == (#[trigger] entries_of(o)).remove(
                        1,
                    ) implies first(rest, utf8("term"), 0) && rest.remove(0).len() == 0 by {
                    assert(entries_of(o).remove(1) =~= seq![entries_of(o)[0]]);
                }
            }
            let t = f.required("term")?;
            f.finish()?;
            let term = to_form(t)?;
            proof {
                let e = construction_entries(SConstruction { term: view_value(term) });
                if sorted_by(f.orig@, entry_lt()) {
                    lemma_entry_lt_strict();
                    assert forall|i: int| 0 <= i < e.len() - 1 implies #[trigger] entry_lt()(
                        e[i],
                        e[i + 1],
                    ) by {}
                    lemma_sorted_by_chain(e, entry_lt());
                    assert(f.orig@.contains(e[0]));
                    assert(f.orig@.contains(e[1]));
                    lemma_entries_determined(f.orig@, e);
                }
            }
            return Ok(Object::Construction(Construction { term }));
        }
        if wire::str_eq(kind, "check_run") {
            proof {
                assert forall|o: SObject|
                    wf_object(o) && kind@ == kind_of(o) && rest == (#[trigger] entries_of(o)).remove(
                        1,
                    ) implies o is CheckRun && rest == six(
                    link_sv(o->CheckRun_0.goal),
                    SValue::Bytes(o->CheckRun_0.signed),
                    link_sv(o->CheckRun_0.checker),
                    text_sv(verdict_text(o->CheckRun_0.verdict)),
                    link_sv(o->CheckRun_0.construction),
                ).remove(1) by {}
            }
            let (g, s, k, v, c) = check_run_fields(fields)?;
            let goal = wire::to_link(&g)?;
            let signed = wire::to_bytes(s)?;
            let checker = wire::to_link(&k)?;
            let verdict = to_verdict(v)?;
            let construction = wire::to_link(&c)?;
            return Ok(Object::CheckRun(CheckRun { construction, goal, checker, verdict, signed }));
        }
        Err(Error::Invalid("not an object"))
    }
}

// ---------------------------------------------------------------------------------------
// Links (core.md: the links of an object are the tag 42 items it contains)

/// `v` is `t`, or holds `t` at any depth.
pub open spec fn contains(v: SValue, t: SValue) -> bool
    decreases v,
{
    v == t || match v {
        SValue::Array(xs) => items_contain(xs, t),
        SValue::Map(es) => entries_contain(es, t),
        _ => false,
    }
}

pub open spec fn items_contain(xs: Seq<SValue>, t: SValue) -> bool
    decreases xs,
{
    xs.len() > 0 && (contains(xs[0], t) || items_contain(xs.drop_first(), t))
}

pub open spec fn entries_contain(es: Seq<(Seq<u8>, SValue)>, t: SValue) -> bool
    decreases es,
{
    es.len() > 0 && (contains(es[0].1, t) || entries_contain(es.drop_first(), t))
}

/// An object links to the object whose content hash is `h`.
pub open spec fn links_to(o: SObject, h: Hash) -> bool {
    contains(object_sv(o), link_sv(h))
}

pub proof fn lemma_items_contain(xs: Seq<SValue>, t: SValue)
    ensures
        items_contain(xs, t) <==> exists|i: int| 0 <= i < xs.len() && #[trigger] contains(xs[i], t),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_items_contain(xs.drop_first(), t);
        if items_contain(xs, t) && !contains(xs[0], t) {
            let i = choose|i: int| 0 <= i < xs.len() - 1 && #[trigger] contains(xs.drop_first()[i], t);
            assert(xs.drop_first()[i] == xs[i + 1]);
        }
        if exists|i: int| 0 <= i < xs.len() && #[trigger] contains(xs[i], t) {
            let i = choose|i: int| 0 <= i < xs.len() && #[trigger] contains(xs[i], t);
            if i > 0 {
                assert(xs.drop_first()[i - 1] == xs[i]);
            }
        }
    }
}

pub proof fn lemma_entries_contain(es: Seq<(Seq<u8>, SValue)>, t: SValue)
    ensures
        entries_contain(es, t) <==> exists|i: int| 0 <= i < es.len() && #[trigger] contains(es[i].1, t),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_entries_contain(es.drop_first(), t);
        if entries_contain(es, t) && !contains(es[0].1, t) {
            let i = choose|i: int| 0 <= i < es.len() - 1 && #[trigger] contains(es.drop_first()[i].1, t);
            assert(es.drop_first()[i] == es[i + 1]);
        }
        if exists|i: int| 0 <= i < es.len() && #[trigger] contains(es[i].1, t) {
            let i = choose|i: int| 0 <= i < es.len() && #[trigger] contains(es[i].1, t);
            if i > 0 {
                assert(es.drop_first()[i - 1] == es[i]);
            }
        }
    }
}

/// Whether `value` contains a link to `h`.
#[verifier::loop_isolation(false)]
pub fn contains_link(value: &Value, h: &Hash) -> (r: bool)
    ensures
        r == contains(view_value(*value), link_sv(*h)),
    decreases value,
{
    let ghost t = link_sv(*h);
    match value {
        Value::Link(b) => {
            let l = wire::link(h);
            match &l {
                Value::Link(lb) => wire::bytes_eq(b.as_slice(), lb.as_slice()),
                _ => false,
            }
        },
        Value::Array(items) => {
            proof {
                lemma_view_items_index(items@);
                lemma_items_contain(view_items(items@), t);
            }
            let mut i: usize = 0;
            while i < items.len()
                invariant
                    i <= items.len(),
                    forall|j: int| 0 <= j < i ==> !contains(view_value(#[trigger] items@[j]), t),
                decreases items.len() - i,
            {
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*items, i as int);
                    assert(*items == value->Array_0);
                    assert(decreases_to!(*value => *items));
                    assert(decreases_to!(*value => items[i as int]));
                }
                if contains_link(&items[i], h) {
                    proof {
                        assert(view_items(items@)[i as int] == view_value(items@[i as int]));
                    }
                    return true;
                }
                i = i + 1;
            }
            proof {
                assert forall|j: int| 0 <= j < view_items(items@).len() implies !#[trigger] contains(
                    view_items(items@)[j],
                    t,
                ) by {
                    assert(!contains(view_value(items@[j]), t));
                }
            }
            false
        },
        Value::Map(entries) => {
            proof {
                lemma_view_entries_index(entries@);
                lemma_entries_contain(view_entries(entries@), t);
            }
            let mut i: usize = 0;
            while i < entries.len()
                invariant
                    i <= entries.len(),
                    forall|j: int|
                        0 <= j < i ==> !contains(view_value(#[trigger] entries@[j].1), t),
                decreases entries.len() - i,
            {
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*entries, i as int);
                    assert(*entries == value->Map_0);
                    assert(decreases_to!(*value => *entries));
                    assert(decreases_to!(*entries => entries[i as int]));
                    assert(decreases_to!(entries[i as int] => entries[i as int].1));
                    assert(decreases_to!(*value => entries[i as int].1));
                }
                if contains_link(&entries[i].1, h) {
                    proof {
                        assert(view_entries(entries@)[i as int].1 == view_value(entries@[i as int].1));
                    }
                    return true;
                }
                i = i + 1;
            }
            proof {
                assert forall|j: int| 0 <= j < view_entries(entries@).len() implies !#[trigger] contains(
                    view_entries(entries@)[j].1,
                    t,
                ) by {
                    assert(!contains(view_value(entries@[j].1), t));
                }
            }
            false
        },
        _ => false,
    }
}

impl Object {
    /// Whether this object links to the object whose content hash is `h`.
    pub fn links_to(&self, h: &Hash) -> (r: bool)
        ensures
            r == links_to(self@, *h),
    {
        contains_link(&self.to_value(), h)
    }

    /// A copy of the object, if it is well formed.
    pub fn copy(&self) -> (r: Option<Object>)
        ensures
            r matches Some(x) ==> wf_object(x@) && enc(object_sv(x@)) == enc(object_sv(self@)),
            wf_object(self@) ==> (r matches Some(x) && x@ == self@),
    {
        match Object::decode(self.encode().as_slice()) {
            Ok(o) => Some(o),
            Err(_) => None,
        }
    }
}

// ---------------------------------------------------------------------------------------
// Distinct objects have distinct content hashes

/// The content hash of an object, as a hash.
pub open spec fn hash_of(o: SObject) -> Hash {
    spec_hash_of(enc(object_sv(o)))
}

impl Goal {
    /// The content hash: the SHA-256 digest of the goal's encoding.
    pub fn content_hash(&self) -> (h: Hash)
        ensures
            h == hash_of(SObject::Goal(self@)),
    {
        let h = Hash::of(cbor::encode(&self.to_value()).as_slice());
        proof {
            assert(h@ == hash_of(SObject::Goal(self@))@);
        }
        h
    }

    /// The goal as a value: what a `solve` call carries.
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == goal_sv(self@),
    {
        let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
        entries.push(entry("spec", wire::clone_value(&self.spec)));
        entries.push(entry("type", wire::text("goal")));
        entries.push(entry("language", wire::link(&self.language)));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= goal_entries(self@));
        }
        Value::Map(entries)
    }

    /// The goal a decoded value holds.
    pub(crate) fn from_value(value: Value) -> (r: Result<Goal, Error>)
        ensures
            r matches Ok(g) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> view_value(value) == goal_sv(g@),
            r matches Ok(g) ==> (wf(view_value(value), MAX_DEPTH as nat) ==> wf_goal(g@)),
            forall|g: SGoal|
                wf_goal(g) && view_value(value) == #[trigger] goal_sv(g) ==> (r matches Ok(x)
                    && x@ == g),
    {
        let ghost v = view_value(value);
        let o = Object::from_value(value)?;
        proof {
            assert forall|g: SGoal| wf_goal(g) && v == #[trigger] goal_sv(g) implies o@
                == SObject::Goal(g) by {
                assert(wf_object(SObject::Goal(g)));
            }
        }
        match o {
            Object::Goal(g) => Ok(g),
            _ => Err(Error::Invalid("not a goal")),
        }
    }
}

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

proof fn lemma_check_run_injective(r: SCheckRun, q: SCheckRun)
    requires
        check_run_entries(r) == check_run_entries(q),
    ensures
        r == q,
{
    lemma_kinds();
    let x = check_run_entries(r);
    let y = check_run_entries(q);
    assert(x[0].1 == y[0].1 && x[2].1 == y[2].1 && x[3].1 == y[3].1 && x[4].1 == y[4].1 && x[5].1
        == y[5].1);
    lemma_link_sv_injective(r.goal, q.goal);
    lemma_link_sv_injective(r.checker, q.checker);
    lemma_link_sv_injective(r.construction, q.construction);
    lemma_text_sv_injective(verdict_text(r.verdict), verdict_text(q.verdict));
    assert(r.signed == q.signed);
}

/// Objects with the same value are of the same kind.
proof fn lemma_same_kind(a: SObject, b: SObject)
    requires
        object_sv(a) == object_sv(b),
    ensures
        kind_of(a) == kind_of(b),
{
    lemma_type_entry(a);
    lemma_type_entry(b);
    assert(entries_of(a)[1] == entries_of(b)[1]);
    lemma_text_sv_injective(kind_of(a), kind_of(b));
}

/// Objects with the same value are the same object.
pub(crate) proof fn lemma_object_sv_injective(a: SObject, b: SObject)
    requires
        object_sv(a) == object_sv(b),
    ensures
        a == b,
{
    lemma_same_kind(a, b);
    lemma_kinds();
    let x = entries_of(a);
    let y = entries_of(b);
    assert(x == y);
    match a {
        SObject::Language(l) => {
            let m = b->Language_0;
            assert(x[0] == y[0] && x[2] == y[2]);
            lemma_text_sv_injective(l.name, m.name);
            assert(l.rules == m.rules);
        },
        SObject::Goal(g) => {
            let h = b->Goal_0;
            assert(x[0] == y[0] && x[2] == y[2]);
            lemma_link_sv_injective(g.language, h.language);
        },
        SObject::Definition(d) => {
            let e = b->Definition_0;
            assert(x[0] == y[0] && x[2] == y[2]);
            lemma_link_sv_injective(d.language, e.language);
        },
        SObject::Construction(_) => {
            assert(x[0] == y[0]);
        },
        SObject::CheckRun(r) => lemma_check_run_injective(r, b->CheckRun_0),
    }
}

/// Distinct well-formed objects have distinct content hashes, unless SHA-256 has a collision.
pub proof fn theorem_content_hash_injective(a: SObject, b: SObject)
    requires
        wf_object(a),
        wf_object(b),
        object_hash(a) == object_hash(b),
    ensures
        a == b || sha256_collides(),
{
    lemma_object_wf(a);
    lemma_object_wf(b);
    let x = enc(object_sv(a));
    let y = enc(object_sv(b));
    if x != y {
        assert(sha256_collision(x, y));
    } else {
        theorem_injective(object_sv(a), object_sv(b));
        lemma_object_sv_injective(a, b);
    }
}

} // verus!

impl Goal {
    pub fn encode(&self) -> Vec<u8> {
        Object::Goal(self.clone()).encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<Goal, Error> {
        match Object::decode(bytes)? {
            Object::Goal(g) => Ok(g),
            _ => Err(Error::Invalid("not a goal")),
        }
    }
}

impl Construction {
    pub fn encode(&self) -> Vec<u8> {
        Object::Construction(self.clone()).encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<Construction, Error> {
        match Object::decode(bytes)? {
            Object::Construction(c) => Ok(c),
            _ => Err(Error::Invalid("not a construction")),
        }
    }

    pub fn content_hash(&self) -> Hash {
        Object::Construction(self.clone()).content_hash()
    }
}

impl Definition {
    pub fn encode(&self) -> Vec<u8> {
        Object::Definition(self.clone()).encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<Definition, Error> {
        match Object::decode(bytes)? {
            Object::Definition(d) => Ok(d),
            _ => Err(Error::Invalid("not a definition")),
        }
    }

    pub fn content_hash(&self) -> Hash {
        Object::Definition(self.clone()).content_hash()
    }
}

impl Language {
    pub fn encode(&self) -> Vec<u8> {
        Object::Language(self.clone()).encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<Language, Error> {
        match Object::decode(bytes)? {
            Object::Language(l) => Ok(l),
            _ => Err(Error::Invalid("not a language")),
        }
    }

    pub fn content_hash(&self) -> Hash {
        Object::Language(self.clone()).content_hash()
    }
}

impl CheckRun {
    pub fn encode(&self) -> Vec<u8> {
        Object::CheckRun(self.clone()).encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<CheckRun, Error> {
        match Object::decode(bytes)? {
            Object::CheckRun(r) => Ok(r),
            _ => Err(Error::Invalid("not a check run")),
        }
    }

    pub fn content_hash(&self) -> Hash {
        Object::CheckRun(self.clone()).content_hash()
    }
}

impl Object {
    /// The content hashes that the object links to, in the order they appear, each once.
    pub fn links(&self) -> Vec<Hash> {
        let mut out = Vec::new();
        let mut push = |v: &Value| collect_links(v, &mut out);
        match self {
            Object::Language(_) => {}
            Object::Goal(g) => {
                push(&g.spec);
                push(&Hash::to_link(&g.language));
            }
            Object::Construction(c) => push(&c.term),
            Object::Definition(d) => {
                push(&d.body);
                push(&Hash::to_link(&d.language));
            }
            Object::CheckRun(r) => {
                push(&Hash::to_link(&r.goal));
                push(&Hash::to_link(&r.checker));
                push(&Hash::to_link(&r.construction));
            }
        }
        out
    }
}

impl Construction {
    /// The goals the term links to are its holes. Telling a goal's link from another needs the
    /// object, so this lists every link of the term; a node fetches each to see which are goals.
    pub fn links(&self) -> Vec<Hash> {
        let mut out = Vec::new();
        collect_links(&self.term, &mut out);
        out
    }
}

fn collect_links(v: &Value, out: &mut Vec<Hash>) {
    match v {
        Value::Link(b) => {
            if let Some(h) = Hash::from_link(b) {
                if !out.contains(&h) {
                    out.push(h);
                }
            }
        }
        Value::Array(items) => items.iter().for_each(|x| collect_links(x, out)),
        Value::Map(entries) => entries.iter().for_each(|(_, x)| collect_links(x, out)),
        _ => {}
    }
}
