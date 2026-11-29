//! The core's messages: envelopes, the two calls, their responses, and failures; and the calls
//! and results that extensions define.
//!
//! Verified: `Envelope::encode` writes the encoding of `envelope_sv`, the envelope as a value, with
//! `ext` and `critical` in key order whatever order the sets hold them in. The decoders never
//! panic.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::assign_op_pattern,
    clippy::redundant_as_str,
    clippy::vec_init_then_push,
    clippy::while_let_loop
)]

use crate::cbor::spec::SValue;
#[cfg(verus_only)]
use crate::cbor::spec::*;
#[cfg(verus_only)]
use crate::cbor::value::*;
use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::lemmas::*;
use crate::object::{decode_value, entry, Goal, Object, SGoal, SObject};
#[cfg(verus_only)]
use crate::object::{goal_sv, object_sv};
#[cfg(verus_only)]
use crate::trusted::{spec_sha256, string_map_view, string_set_view};
use crate::trusted::{string_map_entries, string_set_items};
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, hash_sv, key_before, lemma_entry_lt_strict, lemma_key_before_strict, text_sv, utf8,
};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// The protocol version this crate implements.
pub const VERSION: u64 = 1;

/// The shortest and longest nonce an envelope may carry.
pub const NONCE_MIN: usize = 16;
pub const NONCE_MAX: usize = 64;

/// Every message: one envelope.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    feature = "serde",
    serde(tag = "type", rename = "envelope", deny_unknown_fields)
)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Envelope {
    /// 16 to 64 bytes, best 16 random ones, so that two identical requests differ.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::bytes"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Uint8Array"))]
    pub nonce: Vec<u8>,
    pub payload: Payload,
    /// Each extension's data, by namespace.
    #[cfg_attr(feature = "serde", serde(with = "crate::serialization::byte_map"))]
    #[cfg_attr(feature = "tsify", tsify(type = "Record<string, Uint8Array>"))]
    pub ext: BTreeMap<String, Vec<u8>>,
    /// The namespaces a receiver must implement to act on this message. Each is a key of `ext`.
    pub critical: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(tag = "type", rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(
    feature = "tsify",
    tsify(type = "CronchObject | Call | ({ type: \"response\" } & Response)")
)]
pub enum Payload {
    Response(Response),
    #[cfg_attr(feature = "serde", serde(untagged))]
    Call(Call),
    /// An object sent unasked. A receiver may keep it, and does not respond.
    #[cfg_attr(feature = "serde", serde(untagged))]
    Object(Object),
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(tag = "type", rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(
    feature = "tsify",
    tsify(
        type = "{ type: \"solve\", goal: { type: \"goal\" } & Goal } | { type: \"fetch\", hash: Hash } | Extension"
    )
)]
pub enum Call {
    /// Work on a goal: a construction, complete or partial, or a failure.
    Solve(
        #[cfg_attr(feature = "serde", serde(with = "crate::serialization::goal_field"))]
        #[cfg_attr(feature = "tsify", tsify(type = "{ goal: { type: \"goal\" } & Goal }"))]
        Goal,
    ),
    /// The object with this content hash, `NotFound`, or a failure.
    Fetch(
        #[cfg_attr(feature = "serde", serde(with = "crate::serialization::hash_field"))]
        #[cfg_attr(feature = "tsify", tsify(type = "{ hash: Hash }"))]
        Hash,
    ),
    #[cfg_attr(feature = "serde", serde(untagged))]
    Extension(Extension),
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Response {
    /// The content hash of the request envelope this answers.
    pub request: Hash,
    pub result: Outcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(tag = "type", rename_all = "snake_case"))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(
    feature = "tsify",
    tsify(
        type = "{ type: \"not_found\" } | ({ type: \"failure\" } & Failure) | CronchObject | Extension"
    )
)]
pub enum Outcome {
    NotFound,
    Failure(Failure),
    #[cfg_attr(feature = "serde", serde(untagged))]
    Object(Object),
    #[cfg_attr(feature = "serde", serde(untagged))]
    Extension(Extension),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Extension {
    kind: String,
    fields: Vec<(Vec<u8>, Value)>,
}

impl Extension {
    fn from_fields(kind: String, f: Fields) -> Extension {
        Extension { kind, fields: f.into_entries() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
pub struct Failure {
    pub reason: Reason,
    /// Bytes the reason defines. Never empty.
    #[cfg_attr(
        feature = "serde",
        serde(
            default,
            skip_serializing_if = "Option::is_none",
            with = "crate::serialization::optional_bytes"
        )
    )]
    #[cfg_attr(feature = "tsify", tsify(optional, type = "Uint8Array"))]
    pub detail: Option<Vec<u8>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(feature = "tsify", tsify(type = "string"))]
pub enum Reason {
    /// The node worked on the goal and has no construction to offer.
    Unsolved,
    /// The node does not support the goal's language, or a critical extension.
    Unsupported,
    /// The node declines.
    Refused,
    /// An extension's reason, in its namespace, such as `deadline/v1:expired`. A receiver that
    /// does not recognize one treats it as `Unsolved`.
    Extension(String),
}


impl Reason {
    fn parse(s: String) -> Result<Reason, Error> {
        if wire::str_eq(s.as_str(), "unsolved") {
            Ok(Reason::Unsolved)
        } else if wire::str_eq(s.as_str(), "unsupported") {
            Ok(Reason::Unsupported)
        } else if wire::str_eq(s.as_str(), "refused") {
            Ok(Reason::Refused)
        } else if wire::is_extension_name(s.as_str().as_bytes()) {
            Ok(Reason::Extension(s))
        } else {
            Err(Error::Invalid("not a failure reason"))
        }
    }
}

impl Envelope {
    pub fn decode(bytes: &[u8]) -> Result<Envelope, Error> {
        Envelope::from_value(decode_value(bytes)?)
    }

    fn from_value(value: Value) -> Result<Envelope, Error> {
        let mut f = Fields::of(value, "envelope")?;
        // The version first: a later version may change everything else.
        match f.required("version")? {
            Value::Uint(v) => if v != VERSION {
                return Err(Error::UnsupportedVersion(v));
            },
            _ => return Err(Error::Invalid("`version` isn't an integer")),
        }
        let nonce = wire::to_bytes(f.required("nonce")?)?;
        if nonce.len() < NONCE_MIN || nonce.len() > NONCE_MAX {
            return Err(Error::Invalid("a nonce not 16 to 64 bytes long"));
        }
        let payload = Payload::from_value(f.required("payload")?)?;
        let ext = match f.required("ext")? {
            Value::Map(entries) => ext(entries)?,
            _ => return Err(Error::Invalid("`ext` isn't a map")),
        };
        let mut items = wire::reversed(wire::to_array(f.required("critical")?)?);
        let mut critical = BTreeSet::new();
        let mut last: Option<String> = None;
        loop
            decreases items.len(),
        {
            let item = match items.pop() {
                Some(item) => item,
                None => break,
            };
            let ns = namespace(item)?;
            if !ext.contains_key(&ns) {
                return Err(Error::Invalid("a critical namespace that `ext` lacks"));
            }
            if let Some(prev) = &last {
                if !wire::key_lt(prev.as_str().as_bytes(), ns.as_str().as_bytes()) {
                    return Err(Error::Invalid("`critical` not in strictly ascending order"));
                }
            }
            last = Some(ns.clone());
            critical.insert(ns);
        }
        f.finish()?;
        Ok(Envelope { nonce, payload, ext, critical })
    }
}

/// Each extension's data, by namespace.
fn ext(entries: Vec<(Vec<u8>, Value)>) -> Result<BTreeMap<String, Vec<u8>>, Error> {
    let mut entries = wire::reversed(entries);
    let mut ext = BTreeMap::new();
    loop
        decreases entries.len(),
    {
        let (ns, data) = match entries.pop() {
            Some(e) => e,
            None => break,
        };
        let ns = namespace(Value::Text(ns))?;
        let data = wire::to_bytes(data)?;
        ext.insert(ns, data);
    }
    Ok(ext)
}

impl Payload {
    fn from_value(value: Value) -> Result<Payload, Error> {
        let (kind, mut f) = Fields::any(value)?;
        let payload = if wire::str_eq(kind.as_str(), "solve") {
            Payload::Call(Call::Solve(Goal::from_value(f.required("goal")?)?))
        } else if wire::str_eq(kind.as_str(), "fetch") {
            Payload::Call(Call::Fetch(wire::to_hash(&f.required("hash")?)?))
        } else if wire::str_eq(kind.as_str(), "response") {
            let request = wire::to_hash(&f.required("request")?)?;
            let result = Outcome::from_value(f.required("result")?)?;
            Payload::Response(Response { request, result })
        } else if wire::is_extension_name(kind.as_str().as_bytes()) {
            return Ok(Payload::Call(Call::Extension(Extension::from_fields(kind, f))));
        } else {
            return match Object::from_kind(kind.as_str(), f)? {
                Some(o) => Ok(Payload::Object(o)),
                None => Err(Error::Invalid("not a payload")),
            };
        };
        f.finish()?;
        Ok(payload)
    }
}

impl Outcome {
    pub(crate) fn from_value(value: Value) -> Result<Outcome, Error> {
        let (kind, mut f) = Fields::any(value)?;
        let outcome = if wire::str_eq(kind.as_str(), "not_found") {
            Outcome::NotFound
        } else if wire::str_eq(kind.as_str(), "failure") {
            let reason = Reason::parse(wire::to_text(f.required("reason")?)?)?;
            let detail = match f.optional("detail") {
                Some(v) => Some(wire::to_bytes(v)?),
                None => None,
            };
            if let Some(d) = &detail {
                if d.is_empty() {
                    return Err(Error::Invalid("an empty `detail`"));
                }
            }
            Outcome::Failure(Failure { reason, detail })
        } else if wire::is_extension_name(kind.as_str().as_bytes()) {
            return Ok(Outcome::Extension(Extension::from_fields(kind, f)));
        } else {
            return match Object::from_kind(kind.as_str(), f)? {
                Some(o) => Ok(Outcome::Object(o)),
                None => Err(Error::Invalid("not a result")),
            };
        };
        f.finish()?;
        Ok(outcome)
    }
}

fn namespace(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if !wire::is_namespace(s.as_str().as_bytes()) {
        return Err(Error::Invalid("not an extension namespace"));
    }
    Ok(s)
}

// ---------------------------------------------------------------------------------------
// Messages as values

/// An envelope as a value. Namespaces are held as their UTF-8 bytes, as map keys are.
pub ghost struct SEnvelope {
    pub nonce: Seq<u8>,
    pub payload: SPayload,
    pub ext: Set<(Seq<u8>, Seq<u8>)>,
    pub critical: Set<Seq<u8>>,
}

pub ghost enum SPayload {
    Response(SResponse),
    Call(SCall),
    Object(SObject),
}

pub ghost enum SCall {
    Solve(SGoal),
    Fetch(Hash),
    Extension(SExtension),
}

pub ghost struct SResponse {
    pub request: Hash,
    pub result: SOutcome,
}

pub ghost enum SOutcome {
    NotFound,
    Failure(SFailure),
    Object(SObject),
    Extension(SExtension),
}

pub ghost struct SFailure {
    pub reason: Seq<char>,
    pub detail: Option<Seq<u8>>,
}

/// An extension's call or result: its `type`, and its other fields.
pub ghost struct SExtension {
    pub kind: Seq<char>,
    pub fields: Seq<(Seq<u8>, SValue)>,
}

impl View for Extension {
    type V = SExtension;

    closed spec fn view(&self) -> SExtension {
        SExtension { kind: self.kind@, fields: view_entries(self.fields@) }
    }
}

impl View for Reason {
    type V = Seq<char>;

    open spec fn view(&self) -> Seq<char> {
        match self {
            Reason::Unsolved => "unsolved"@,
            Reason::Unsupported => "unsupported"@,
            Reason::Refused => "refused"@,
            Reason::Extension(s) => s@,
        }
    }
}

impl View for Failure {
    type V = SFailure;

    open spec fn view(&self) -> SFailure {
        SFailure {
            reason: self.reason@,
            detail: match self.detail {
                Some(d) => Some(d@),
                None => None,
            },
        }
    }
}

impl View for Outcome {
    type V = SOutcome;

    open spec fn view(&self) -> SOutcome {
        match self {
            Outcome::NotFound => SOutcome::NotFound,
            Outcome::Failure(f) => SOutcome::Failure(f@),
            Outcome::Object(o) => SOutcome::Object(o@),
            Outcome::Extension(e) => SOutcome::Extension(e@),
        }
    }
}

impl View for Call {
    type V = SCall;

    open spec fn view(&self) -> SCall {
        match self {
            Call::Solve(g) => SCall::Solve(g@),
            Call::Fetch(h) => SCall::Fetch(*h),
            Call::Extension(e) => SCall::Extension(e@),
        }
    }
}

impl View for Payload {
    type V = SPayload;

    open spec fn view(&self) -> SPayload {
        match self {
            Payload::Response(r) => SPayload::Response(
                SResponse { request: r.request, result: r.result@ },
            ),
            Payload::Call(c) => SPayload::Call(c@),
            Payload::Object(o) => SPayload::Object(o@),
        }
    }
}

impl View for Envelope {
    type V = SEnvelope;

    open spec fn view(&self) -> SEnvelope {
        SEnvelope {
            nonce: self.nonce@,
            payload: self.payload@,
            ext: string_map_view(self.ext@),
            critical: string_set_view(self.critical@),
        }
    }
}

/// `es` with `e` before the first entry whose key comes after its own.
pub open spec fn with_entry(es: Seq<(Seq<u8>, SValue)>, e: (Seq<u8>, SValue)) -> Seq<
    (Seq<u8>, SValue),
>
    decreases es.len(),
{
    if es.len() == 0 {
        seq![e]
    } else if key_lt(e.0, es[0].0) {
        seq![e] + es
    } else {
        seq![es[0]] + with_entry(es.drop_first(), e)
    }
}

pub open spec fn extension_sv(e: SExtension) -> SValue {
    SValue::Map(with_entry(e.fields, (utf8("type"), text_sv(e.kind))))
}

pub open spec fn outcome_sv(o: SOutcome) -> SValue {
    match o {
        SOutcome::NotFound => SValue::Map(seq![(utf8("type"), text_sv("not_found"@))]),
        SOutcome::Failure(f) => SValue::Map(
            match f.detail {
                Some(d) => seq![
                    (utf8("type"), text_sv("failure"@)),
                    (utf8("detail"), SValue::Bytes(d)),
                    (utf8("reason"), text_sv(f.reason)),
                ],
                None => seq![
                    (utf8("type"), text_sv("failure"@)),
                    (utf8("reason"), text_sv(f.reason)),
                ],
            },
        ),
        SOutcome::Object(x) => object_sv(x),
        SOutcome::Extension(e) => extension_sv(e),
    }
}

pub open spec fn payload_sv(p: SPayload) -> SValue {
    match p {
        SPayload::Response(r) => SValue::Map(
            seq![
                (utf8("type"), text_sv("response"@)),
                (utf8("result"), outcome_sv(r.result)),
                (utf8("request"), hash_sv(r.request)),
            ],
        ),
        SPayload::Call(SCall::Solve(g)) => SValue::Map(
            seq![(utf8("goal"), goal_sv(g)), (utf8("type"), text_sv("solve"@))],
        ),
        SPayload::Call(SCall::Fetch(h)) => SValue::Map(
            seq![(utf8("hash"), hash_sv(h)), (utf8("type"), text_sv("fetch"@))],
        ),
        SPayload::Call(SCall::Extension(e)) => extension_sv(e),
        SPayload::Object(x) => object_sv(x),
    }
}

/// `ext`: each namespace's data, in key order.
pub open spec fn ext_sv(ext: Set<(Seq<u8>, Seq<u8>)>) -> SValue {
    SValue::Map(
        listing_by(ext.map(|e: (Seq<u8>, Seq<u8>)| (e.0, SValue::Bytes(e.1))), entry_lt()),
    )
}

/// `critical`: its namespaces, in key order.
pub open spec fn critical_sv(critical: Set<Seq<u8>>) -> SValue {
    SValue::Array(listing_by(critical, key_before()).map_values(|k: Seq<u8>| SValue::Text(k)))
}

pub open spec fn envelope_sv(e: SEnvelope) -> SValue {
    SValue::Map(
        seq![
            (utf8("ext"), ext_sv(e.ext)),
            (utf8("type"), text_sv("envelope"@)),
            (utf8("nonce"), SValue::Bytes(e.nonce)),
            (utf8("payload"), payload_sv(e.payload)),
            (utf8("version"), SValue::Uint(VERSION as nat)),
            (utf8("critical"), critical_sv(e.critical)),
        ],
    )
}

impl Extension {
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == extension_sv(self@),
    {
        let mut entries = wire::copy_entries(self.fields.as_slice());
        let ghost es = view_entries(entries@);
        let ghost t = (utf8("type"), text_sv(self.kind@));
        let key = wire::copy("type".as_bytes());
        proof {
            lemma_view_entries_index(entries@);
            assert(es.skip(0) =~= es);
            assert(es.take(0) + with_entry(es, t) =~= with_entry(es, t));
        }
        let mut at: usize = 0;
        loop
            invariant
                at <= entries@.len(),
                es == view_entries(entries@),
                es.len() == entries@.len(),
                forall|j: int|
                    0 <= j < entries@.len() ==> #[trigger] es[j] == (
                        entries@[j].0@,
                        view_value(entries@[j].1),
                    ),
                key@ == t.0,
                with_entry(es, t) == es.take(at as int) + with_entry(es.skip(at as int), t),
            ensures
                at <= entries@.len(),
                with_entry(es, t) == es.take(at as int) + seq![t] + es.skip(at as int),
            decreases entries@.len() - at,
        {
            if at == entries.len() {
                proof {
                    assert(es.skip(at as int) =~= Seq::<(Seq<u8>, SValue)>::empty());
                }
                break;
            }
            let after = wire::key_lt(key.as_slice(), entries[at].0.as_slice());
            proof {
                let rest = es.skip(at as int);
                assert(rest[0] == es[at as int]);
                assert(after == key_lt(t.0, rest[0].0));
            }
            if after {
                break;
            }
            proof {
                let rest = es.skip(at as int);
                assert(rest.drop_first() =~= es.skip(at + 1));
                assert(es.take(at + 1) =~= es.take(at as int) + seq![rest[0]]);
            }
            at = at + 1;
        }
        entries.insert(at, (key, wire::text(self.kind.as_str())));
        proof {
            lemma_view_entries_index(entries@);
            assert(view_entries(entries@) =~= with_entry(es, t));
        }
        Value::Map(entries)
    }
}

/// The text of a failure reason.
fn reason_text(reason: &Reason) -> (v: Value)
    ensures
        view_value(v) == text_sv(reason@),
{
    match reason {
        Reason::Unsolved => wire::text("unsolved"),
        Reason::Unsupported => wire::text("unsupported"),
        Reason::Refused => wire::text("refused"),
        Reason::Extension(s) => wire::text(s.as_str()),
    }
}

impl Outcome {
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == outcome_sv(self@),
    {
        match self {
            Outcome::Object(o) => o.to_value(),
            Outcome::NotFound => {
                let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
                es.push(entry("type", wire::text("not_found")));
                proof {
                    lemma_view_entries_index(es@);
                    assert(view_entries(es@) =~= seq![(utf8("type"), text_sv("not_found"@))]);
                }
                Value::Map(es)
            },
            Outcome::Failure(failure) => {
                let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
                es.push(entry("type", wire::text("failure")));
                if let Some(detail) = &failure.detail {
                    es.push(entry("detail", wire::bytes(detail.as_slice())));
                }
                es.push(entry("reason", reason_text(&failure.reason)));
                proof {
                    lemma_view_entries_index(es@);
                    match outcome_sv(self@) {
                        SValue::Map(target) => assert(view_entries(es@) =~= target),
                        _ => {},
                    }
                }
                Value::Map(es)
            },
            Outcome::Extension(e) => e.to_value(),
        }
    }
}

impl Payload {
    fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == payload_sv(self@),
    {
        match self {
            Payload::Object(o) => o.to_value(),
            Payload::Call(Call::Solve(goal)) => {
                let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
                es.push(entry("goal", goal.to_value()));
                es.push(entry("type", wire::text("solve")));
                proof {
                    lemma_view_entries_index(es@);
                    assert(view_entries(es@) =~= seq![
                        (utf8("goal"), goal_sv(goal@)),
                        (utf8("type"), text_sv("solve"@)),
                    ]);
                }
                Value::Map(es)
            },
            Payload::Call(Call::Fetch(hash)) => {
                let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
                es.push(entry("hash", wire::hash(hash)));
                es.push(entry("type", wire::text("fetch")));
                proof {
                    lemma_view_entries_index(es@);
                    assert(view_entries(es@) =~= seq![
                        (utf8("hash"), hash_sv(*hash)),
                        (utf8("type"), text_sv("fetch"@)),
                    ]);
                }
                Value::Map(es)
            },
            Payload::Call(Call::Extension(e)) => e.to_value(),
            Payload::Response(r) => {
                let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
                es.push(entry("type", wire::text("response")));
                es.push(entry("result", r.result.to_value()));
                es.push(entry("request", wire::hash(&r.request)));
                proof {
                    lemma_view_entries_index(es@);
                    assert(view_entries(es@) =~= seq![
                        (utf8("type"), text_sv("response"@)),
                        (utf8("result"), outcome_sv(r.result@)),
                        (utf8("request"), hash_sv(r.request)),
                    ]);
                }
                Value::Map(es)
            },
        }
    }
}

/// `ext` as a map in key order.
fn ext_value(ext: &BTreeMap<String, Vec<u8>>) -> (v: Value)
    ensures
        view_value(v) == ext_sv(string_map_view(ext@)),
{
    broadcast use Seq::to_set_ensures;

    let pairs = string_map_entries(ext);
    let ghost bp = pairs@.map_values(|e: (Vec<u8>, Vec<u8>)| (e.0@, e.1@));
    let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
    let mut i: usize = 0;
    while i < pairs.len()
        invariant
            i <= pairs@.len(),
            es@.len() == i,
            forall|j: int|
                0 <= j < i ==> (#[trigger] es@[j]).0@ == pairs@[j].0@ && view_value(es@[j].1)
                    == SValue::Bytes(pairs@[j].1@),
        decreases pairs@.len() - i,
    {
        let (k, d) = &pairs[i];
        es.push((wire::copy(k.as_slice()), wire::bytes(d.as_slice())));
        i = i + 1;
    }
    let ghost target = string_map_view(ext@).map(|e: (Seq<u8>, Seq<u8>)| (e.0, SValue::Bytes(e.1)));
    proof {
        lemma_view_entries_index(es@);
        let ve = view_entries(es@);
        assert forall|y| ve.to_set().contains(y) implies target.contains(y) by {
            let j = choose|j: int| 0 <= j < ve.len() && ve[j] == y;
            assert(bp[j] == (pairs@[j].0@, pairs@[j].1@));
            assert(bp.to_set().contains(bp[j]));
            assert(y == (bp[j].0, SValue::Bytes(bp[j].1)));
        }
        assert forall|y| target.contains(y) implies ve.to_set().contains(y) by {
            let p = choose|p: (Seq<u8>, Seq<u8>)|
                string_map_view(ext@).contains(p) && y == (p.0, SValue::Bytes(p.1));
            assert(bp.to_set().contains(p));
            let j = choose|j: int| 0 <= j < bp.len() && bp[j] == p;
            assert(ve[j] == y);
        }
        assert(ve.to_set() =~= target);
    }
    let sorted = wire::sort_entries(es);
    proof {
        lemma_entry_lt_strict();
        lemma_listing_by(target, view_entries(sorted@), entry_lt());
    }
    Value::Map(sorted)
}

/// `critical` as an array in key order.
fn critical_value(critical: &BTreeSet<String>) -> (v: Value)
    ensures
        view_value(v) == critical_sv(string_set_view(critical@)),
{
    broadcast use Seq::to_set_ensures;

    let names = string_set_items(critical);
    let ghost bn = names@.map_values(|b: Vec<u8>| b@);
    let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
    let mut i: usize = 0;
    while i < names.len()
        invariant
            i <= names@.len(),
            es@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] es@[j]).0@ == names@[j]@,
        decreases names@.len() - i,
    {
        es.push((wire::copy(names[i].as_slice()), Value::Uint(0)));
        i = i + 1;
    }
    let sorted = wire::sort_entries(es);
    let mut items: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    while i < sorted.len()
        invariant
            i <= sorted@.len(),
            items@.len() == i,
            forall|j: int|
                0 <= j < i ==> view_value(#[trigger] items@[j]) == SValue::Text(sorted@[j].0@),
        decreases sorted@.len() - i,
    {
        items.push(Value::Text(wire::copy(sorted[i].0.as_slice())));
        i = i + 1;
    }
    proof {
        let target = string_set_view(critical@);
        lemma_view_entries_index(es@);
        lemma_view_entries_index(sorted@);
        lemma_view_items_index(items@);
        let ve = view_entries(es@);
        let vs = view_entries(sorted@);
        let keys = vs.map_values(|e: (Seq<u8>, SValue)| e.0);
        assert(sorted_by(keys, key_before())) by {
            assert forall|a: int, b: int| 0 <= a < b < keys.len() implies #[trigger] key_before()(
                keys[a],
                keys[b],
            ) by {
                assert(entry_lt()(vs[a], vs[b]));
            }
        }
        assert forall|y| keys.to_set().contains(y) implies target.contains(y) by {
            let j = choose|j: int| 0 <= j < keys.len() && keys[j] == y;
            assert(vs.to_set().contains(vs[j]));
            assert(ve.to_set().contains(vs[j]));
            let m = choose|m: int| 0 <= m < ve.len() && ve[m] == vs[j];
            assert(bn[m] == names@[m]@);
            assert(bn.to_set().contains(bn[m]));
        }
        assert forall|y| target.contains(y) implies keys.to_set().contains(y) by {
            assert(bn.to_set().contains(y));
            let m = choose|m: int| 0 <= m < bn.len() && bn[m] == y;
            assert(ve.to_set().contains(ve[m]));
            assert(vs.to_set().contains(ve[m]));
            let j = choose|j: int| 0 <= j < vs.len() && vs[j] == ve[m];
            assert(keys[j] == y);
        }
        assert(keys.to_set() =~= target);
        lemma_key_before_strict();
        lemma_listing_by(target, keys, key_before());
        assert(view_items(items@) =~= keys.map_values(|k: Seq<u8>| SValue::Text(k)));
    }
    Value::Array(items)
}

impl Envelope {
    pub fn encode(&self) -> (out: Vec<u8>)
        ensures
            out@ == enc(envelope_sv(self@)),
    {
        cbor::encode(&self.to_value())
    }

    /// The hash a response to this envelope names in its `request`.
    pub fn request_hash(&self) -> (h: Hash)
        ensures
            h@ == spec_sha256(enc(envelope_sv(self@)))@,
    {
        Hash::of(self.encode().as_slice())
    }

    fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == envelope_sv(self@),
    {
        let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
        es.push(entry("ext", ext_value(&self.ext)));
        es.push(entry("type", wire::text("envelope")));
        es.push(entry("nonce", wire::bytes(self.nonce.as_slice())));
        es.push(entry("payload", self.payload.to_value()));
        es.push(entry("version", Value::Uint(VERSION)));
        es.push(entry("critical", critical_value(&self.critical)));
        proof {
            lemma_view_entries_index(es@);
            match envelope_sv(self@) {
                SValue::Map(target) => assert(view_entries(es@) =~= target),
                _ => {},
            }
        }
        Value::Map(es)
    }
}

} // verus!

impl Clone for Extension {
    fn clone(&self) -> Extension {
        Extension {
            kind: self.kind.clone(),
            fields: self
                .fields
                .iter()
                .map(|(k, v)| (k.clone(), wire::clone_value(v)))
                .collect(),
        }
    }
}

impl Extension {
    pub fn new(kind: &str, fields: Vec<(String, Value)>) -> Option<Extension> {
        if !wire::is_extension_name(kind.as_bytes()) || fields.iter().any(|(k, _)| k == "type") {
            return None;
        }
        let mut fields: Vec<(Vec<u8>, Value)> = fields
            .into_iter()
            .map(|(k, v)| (k.into_bytes(), v))
            .collect();
        fields.sort_by(|(a, _), (b, _)| wire::key_order(a, b));
        if fields.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }
        Some(Extension {
            kind: kind.into(),
            fields,
        })
    }

    /// The `type`, such as `reuse/v1:lookup`.
    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn namespace(&self) -> &str {
        self.kind
            .split_once(':')
            .map_or(self.kind.as_str(), |(ns, _)| ns)
    }

    /// Every field but `type`, in key order.
    pub fn fields(&self) -> &[(Vec<u8>, Value)] {
        &self.fields
    }

    #[cfg(any(feature = "execution", feature = "jobs", feature = "reuse"))]
    pub(crate) fn known(kind: &str, fields: Vec<(&str, Value)>) -> Extension {
        let mut fields: Vec<(Vec<u8>, Value)> = fields
            .into_iter()
            .map(|(k, v)| (k.as_bytes().to_vec(), v))
            .collect();
        fields.sort_by(|(a, _), (b, _)| wire::key_order(a, b));
        Extension {
            kind: kind.into(),
            fields,
        }
    }

    #[cfg(any(feature = "execution", feature = "jobs", feature = "reuse"))]
    pub(crate) fn reader(&self) -> Fields {
        Fields::untyped(
            self.fields
                .iter()
                .map(|(k, v)| (k.clone(), wire::clone_value(v)))
                .collect(),
        )
    }
}

impl Reason {
    pub fn as_str(&self) -> &str {
        match self {
            Reason::Unsolved => "unsolved",
            Reason::Unsupported => "unsupported",
            Reason::Refused => "refused",
            Reason::Extension(s) => s,
        }
    }
}

impl Envelope {
    /// An envelope with no extensions.
    pub fn new(nonce: Vec<u8>, payload: Payload) -> Envelope {
        Envelope {
            nonce,
            payload,
            ext: BTreeMap::new(),
            critical: BTreeSet::new(),
        }
    }

    /// A namespace in `critical` that is not one of `implemented`: if there is one, the
    /// receiver answers a call with `unsupported`, and discards anything else.
    pub fn unsupported_critical<'a>(&'a self, implemented: &[&str]) -> Option<&'a str> {
        self.critical
            .iter()
            .map(String::as_str)
            .find(|ns| !implemented.contains(ns))
    }
}

/// Why a requester discards a response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mismatch {
    /// The envelope sent was not a call.
    NotACall,
    /// The response answers some other request.
    OtherRequest,
    /// The result is not one the call allows.
    WrongKind,
    /// A construction for a goal other than the one asked about.
    OtherGoal,
    /// A fetched object whose content hash is not the one asked for.
    OtherObject,
}

/// The result of `response`, if it is an answer `request` allows. What is accepted still has to
/// be checked before anyone relies on it. An extension result is accepted if its namespace is
/// the call's own or is in the call's `ext`; the extension then checks that it defines that
/// result for that call.
pub fn accept<'a>(request: &Envelope, response: &'a Response) -> Result<&'a Outcome, Mismatch> {
    let Payload::Call(call) = &request.payload else {
        return Err(Mismatch::NotACall);
    };
    if response.request != request.request_hash() {
        return Err(Mismatch::OtherRequest);
    }
    match (call, &response.result) {
        (_, Outcome::Failure(_)) => {}
        (_, Outcome::Extension(e)) => {
            let own = matches!(call, Call::Extension(c) if c.namespace() == e.namespace());
            if !own && !request.ext.contains_key(e.namespace()) {
                return Err(Mismatch::WrongKind);
            }
        }
        (Call::Solve(goal), Outcome::Object(Object::Construction(c))) => {
            if c.goal != goal.content_hash() {
                return Err(Mismatch::OtherGoal);
            }
        }
        (Call::Fetch(hash), Outcome::Object(o)) => {
            if o.content_hash() != *hash {
                return Err(Mismatch::OtherObject);
            }
        }
        (Call::Fetch(_), Outcome::NotFound) => {}
        _ => return Err(Mismatch::WrongKind),
    }
    Ok(&response.result)
}
