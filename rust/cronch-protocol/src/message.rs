//! The core's messages: envelopes, the two calls, their responses, and failures; and the calls
//! and results that extensions define.
//!
//! Verified: `Envelope::encode` writes the encoding of `envelope_sv`, the envelope as a value, with
//! `ext` in key order whatever order the map holds it in. `Envelope::decode`
//! accepts bytes only if they are the encoding of the envelope it returns, so decoding then
//! encoding gives back the same bytes. The decoders never panic. `accept` discards exactly the
//! responses that `spec_accept`, the correlation rules of the core, says a requester discards.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(
    clippy::assign_op_pattern,
    clippy::redundant_as_str,
    clippy::vec_init_then_push,
    clippy::while_let_loop
)]

#[cfg(verus_only)]
use crate::cbor::lemmas::{lemma_seq_lt_asymmetric, lemma_seq_lt_irreflexive};
use crate::cbor::spec::SValue;
#[cfg(verus_only)]
use crate::cbor::spec::*;
#[cfg(verus_only)]
use crate::cbor::theorems::theorem_injective;
#[cfg(verus_only)]
use crate::cbor::value::*;
use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
#[cfg(verus_only)]
use crate::lemmas::*;
use crate::object::{decode_value, entry, Goal, Object, SGoal, SObject};
#[cfg(verus_only)]
use crate::object::{goal_sv, object_hash, object_sv};
#[cfg(verus_only)]
use crate::trusted::{spec_sha256, string_map_view};
use crate::trusted::{string_map_entries, string_map_get, string_map_insert};
use crate::wire::{self, Fields};
#[cfg(verus_only)]
use crate::wire::{
    entry_lt, first, hash_set_sv, hash_sv, key_before, lemma_entries_determined,
    lemma_entry_lt_strict, lemma_key_before_strict, lemma_short_key_lt, lemma_wf_entries_sorted,
    spec_requirement, text_sv, utf8,
};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::string::is_ascii;
#[cfg(verus_only)]
use vstd::utf8::{
    encode_utf8, encode_utf8_decode_utf8, encode_utf8_valid_utf8, is_char_boundary,
    length_of_first_scalar, pop_first_scalar, valid_utf8,
};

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
    /// The namespaces and extension names a receiver must understand to act on the message,
    /// strictly ascending in key order (`wire::key_order`), each namespace a key of `ext`.
    /// `require` keeps them so.
    pub required: Vec<String>,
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
        type = "{ type: \"solve\", goal: { type: \"goal\" } & Goal, objects?: CronchObject[] } | { type: \"fetch\", hash: Hash } | Extension"
    )
)]
pub enum Call {
    /// Work on a goal: a construction, complete or partial, or a failure.
    Solve(
        #[cfg_attr(feature = "serde", serde(with = "crate::serialization::solve_fields"))]
        #[cfg_attr(
            feature = "tsify",
            tsify(type = "{ goal: { type: \"goal\" } & Goal, objects?: CronchObject[] }")
        )]
        Solve,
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

/// A goal, and the objects it links that the requester supplies: each reachable from the goal,
/// strictly ascending by content hash. `Solve::carrying` keeps them so.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Solve {
    goal: Goal,
    objects: Vec<Object>,
}

impl Solve {
    /// A `solve` for `goal` that carries no objects.
    pub fn new(goal: Goal) -> (s: Solve)
        ensures
            s@ == (SSolve { goal: goal@, objects: Seq::empty() }),
    {
        let s = Solve { goal, objects: Vec::new() };
        proof {
            assert(s@.objects =~= Seq::<SObject>::empty());
        }
        s
    }

    pub fn goal(&self) -> (g: &Goal)
        ensures
            g@ == self@.goal,
    {
        &self.goal
    }

    pub fn objects(&self) -> &[Object] {
        self.objects.as_slice()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "tsify", derive(tsify::Tsify))]
#[cfg_attr(
    feature = "tsify",
    tsify(type = "{ request: Hash, result: Outcome, objects?: CronchObject[] }")
)]
/// An answer, and the objects its result links that the responder supplies: each reachable from
/// the result, strictly ascending by content hash. `Response::carrying` keeps them so.
pub struct Response {
    /// The content hash of the request envelope this answers.
    pub request: Hash,
    pub result: Outcome,
    objects: Vec<Object>,
}

impl Response {
    /// The answer `result` to `request`, carrying no objects.
    pub fn new(request: Hash, result: Outcome) -> (r: Response)
        ensures
            r@ == (SResponse { request, result: result@, objects: Seq::empty() }),
    {
        let r = Response { request, result, objects: Vec::new() };
        proof {
            assert(r@.objects =~= Seq::<SObject>::empty());
        }
        r
    }

    /// `result`, for proofs outside this module, to which Verus keeps the fields opaque.
    pub(crate) fn outcome(&self) -> (o: &Outcome)
        ensures
            o@ == self@.result,
    {
        &self.result
    }

    pub fn objects(&self) -> &[Object] {
        self.objects.as_slice()
    }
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
    fn from_fields(kind: String, f: Fields) -> (r: Extension)
        ensures
            r@ == (SExtension { kind: kind@, fields: f@ }),
    {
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
    /// The node does not support the goal's language, or does not understand a requirement.
    Unsupported,
    /// The node declines.
    Refused,
    /// The node lacks objects the goal links. The detail lists their content hashes.
    Missing,
    /// An extension's reason, in its namespace, such as `deadline/v1:expired`. A receiver that
    /// does not recognize one treats it as `Unsolved`.
    Extension(String),
}


impl Reason {
    fn parse(s: String) -> (r: Result<Reason, Error>)
        ensures
            r matches Ok(x) ==> x@ == s@,
    {
        if wire::str_eq(s.as_str(), "unsolved") {
            Ok(Reason::Unsolved)
        } else if wire::str_eq(s.as_str(), "unsupported") {
            Ok(Reason::Unsupported)
        } else if wire::str_eq(s.as_str(), "refused") {
            Ok(Reason::Refused)
        } else if wire::str_eq(s.as_str(), "missing") {
            Ok(Reason::Missing)
        } else if wire::is_extension_name(s.as_str().as_bytes()) {
            Ok(Reason::Extension(s))
        } else {
            Err(Error::Invalid("not a failure reason"))
        }
    }
}

impl Envelope {
    pub fn decode(bytes: &[u8]) -> (r: Result<Envelope, Error>)
        ensures
            r matches Ok(e) ==> bytes@ == enc(envelope_sv(e@)),
    {
        let value = decode_value(bytes)?;
        let ghost v = view_value(value);
        let e = Envelope::from_value(value)?;
        proof {
            assert(wf(v, MAX_DEPTH as nat));
        }
        Ok(e)
    }

    fn from_value(value: Value) -> (r: Result<Envelope, Error>)
        ensures
            r matches Ok(e) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> view_value(value) == envelope_sv(e@),
    {
        let ghost whole = view_value(value);
        let mut f = Fields::of(value, "envelope")?;
        let ghost orig = f.orig@;
        // The version first: a later version may change everything else.
        let vv = f.required("version")?;
        let ghost version_v = view_value(vv);
        match vv {
            Value::Uint(v) => if v != VERSION {
                return Err(Error::UnsupportedVersion(v));
            },
            _ => return Err(Error::Invalid("`version` isn't an integer")),
        }
        let nv = f.required("nonce")?;
        let ghost nonce_v = view_value(nv);
        let nonce = wire::to_bytes(nv)?;
        if nonce.len() < NONCE_MIN || nonce.len() > NONCE_MAX {
            return Err(Error::Invalid("a nonce not 16 to 64 bytes long"));
        }
        let pv = f.required("payload")?;
        let ghost payload_v = view_value(pv);
        let payload = Payload::from_value(pv)?;
        let ev = f.required("ext")?;
        let ghost ext_v = view_value(ev);
        let ext = match ev {
            Value::Map(entries) => {
                let m = extensions(entries)?;
                proof {
                    assert(sorted_by(ext_v->Map_0, entry_lt()) ==> ext_v == ext_sv(
                        string_map_view(m@),
                    ));
                }
                m
            },
            _ => return Err(Error::Invalid("`ext` isn't a map")),
        };
        let rv = f.required("required")?;
        let ghost required_v = view_value(rv);
        let required = requirements(wire::to_array(rv)?, &ext)?;
        f.finish()?;
        let e = Envelope { nonce, payload, ext, required };
        proof {
            assert(orig.contains((utf8("version"), version_v)));
            assert forall|d: nat| #[trigger] wf(whole, d) implies whole == envelope_sv(e@) by {
                lemma_envelope_value(orig, e@, payload_v, ext_v, required_v, d);
            }
        }
        Ok(e)
    }
}

/// Each extension's data, by namespace.
fn extensions(entries: Vec<(Vec<u8>, Value)>) -> (r: Result<
    BTreeMap<String, Vec<u8>>,
    Error,
>)
    ensures
        r matches Ok(m) ==> (sorted_by(view_entries(entries@), entry_lt()) ==> SValue::Map(
            view_entries(entries@),
        ) == ext_sv(string_map_view(m@))),
{
    broadcast use Seq::to_set_ensures;

    let ghost all = view_entries(entries@);
    let ghost n = entries@.len() as int;
    proof {
        lemma_view_entries_index(entries@);
    }
    let ghost orig = entries@;
    let mut entries = wire::reversed(entries);
    let mut ext = BTreeMap::new();
    let ghost mut k: int = 0;
    proof {
        assert(string_map_view(ext@) =~= Set::empty()) by {
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            assert(ext@ =~= Map::empty());
            assert(ext@.kv_pairs() =~= Set::empty());
        }
        assert(ext_entries(Set::empty()) =~= all.take(0).to_set());
    }
    loop
        invariant
            0 <= k <= n,
            all.len() == n,
            orig.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] all[j] == (orig[j].0@, view_value(orig[j].1)),
            entries@ == orig.subrange(k, n).reverse(),
            sorted_by(all, entry_lt()) ==> ext_entries(string_map_view(ext@)) == all.take(k).to_set(),
        ensures
            k == n,
        decreases n - k,
    {
        let (ns, data) = match entries.pop() {
            Some(e) => e,
            None => {
                proof {
                    assert(orig.subrange(k, n).len() == 0);
                }
                break;
            },
        };
        let ghost x = all[k];
        proof {
            assert(orig.subrange(k, n).reverse().last() == orig[k]);
            assert(entries@ =~= orig.subrange(k + 1, n).reverse());
            assert(x == (ns@, view_value(data)));
        }
        let ns = namespace(Value::Text(ns))?;
        let data = wire::to_bytes(data)?;
        let ghost before = string_map_view(ext@);
        let ghost key = x.0;
        let ghost pair = (key, data@);
        string_map_insert(&mut ext, ns, data);
        proof {
            assert(x == (pair.0, SValue::Bytes(pair.1)));
            if sorted_by(all, entry_lt()) {
                lemma_entry_lt_strict();
                assert forall|e: (Seq<u8>, Seq<u8>)| before.contains(e) implies e.0 != key by {
                    assert(ext_entries(before).contains((e.0, SValue::Bytes(e.1))));
                    assert(all.take(k).to_set().contains((e.0, SValue::Bytes(e.1))));
                    let j = choose|j: int| 0 <= j < all.take(k).len() && all.take(k)[j] == (e.0, SValue::Bytes(e.1));
                    assert(entry_lt()(all[j], all[k]));
                    lemma_seq_lt_irreflexive(enc_key(key));
                }
                assert(string_map_view(ext@) =~= before.insert(pair));
                let prev = all.take(k);
                let next = all.take(k + 1);
                assert(next =~= prev.push(x));
                assert(ext_entries(before.insert(pair)) =~= next.to_set()) by {
                    assert forall|y| ext_entries(before.insert(pair)).contains(y) implies next.to_set().contains(y) by {
                        let e = choose|e: (Seq<u8>, Seq<u8>)| before.insert(pair).contains(e) && y == (e.0, SValue::Bytes(e.1));
                        if e != pair {
                            assert(ext_entries(before).contains(y));
                            assert(prev.to_set().contains(y));
                            let j = choose|j: int| 0 <= j < prev.len() && prev[j] == y;
                            assert(next[j] == y);
                        } else {
                            assert(next[k] == y);
                        }
                    }
                    assert forall|y| next.to_set().contains(y) implies ext_entries(before.insert(pair)).contains(y) by {
                        let j = choose|j: int| 0 <= j < next.len() && next[j] == y;
                        if j == k {
                            assert(before.insert(pair).contains(pair));
                        } else {
                            assert(prev[j] == y);
                            assert(prev.to_set().contains(y));
                            assert(ext_entries(before).contains(y));
                            let e = choose|e: (Seq<u8>, Seq<u8>)| before.contains(e) && y == (e.0, SValue::Bytes(e.1));
                            assert(before.insert(pair).contains(e));
                        }
                    }
                }
            }
            k = k + 1;
        }
    }
    proof {
        assert(all.take(n) =~= all);
        if sorted_by(all, entry_lt()) {
            lemma_entry_lt_strict();
            lemma_listing_by(all.to_set(), all, entry_lt());
        }
    }
    Ok(ext)
}

/// The requirements: namespaces and extension names, strictly ascending in key order, each
/// namespace a key of `ext`.
#[verifier::spinoff_prover]
fn requirements(items: Vec<Value>, ext: &BTreeMap<String, Vec<u8>>) -> (r: Result<
    Vec<String>,
    Error,
>)
    ensures
        r matches Ok(q) ==> SValue::Array(view_items(items@)) == required_sv(strings(q@)),
{
    let ghost all = view_items(items@);
    let ghost orig = items@;
    let ghost n = items@.len() as int;
    proof {
        lemma_view_items_index(items@);
    }
    let mut items = wire::reversed(items);
    let mut out: Vec<String> = Vec::new();
    let ghost mut k: int = 0;
    loop
        invariant
            0 <= k <= n,
            all.len() == n,
            orig.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] all[j] == view_value(orig[j]),
            items@ == orig.subrange(k, n).reverse(),
            out@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] all[j] == text_sv(out@[j]@),
        ensures
            k == n,
        decreases n - k,
    {
        let item = match items.pop() {
            Some(x) => x,
            None => {
                proof {
                    assert(orig.subrange(k, n).len() == 0);
                }
                break;
            },
        };
        proof {
            assert(orig.subrange(k, n).reverse().last() == orig[k]);
            assert(items@ =~= orig.subrange(k + 1, n).reverse());
        }
        let s = wire::to_text(item)?;
        if wire::is_namespace(s.as_str().as_bytes()) {
            if string_map_get(ext, s.as_str()).is_none() {
                return Err(Error::Invalid("a required namespace not in `ext`"));
            }
        } else if !wire::is_extension_name(s.as_str().as_bytes()) {
            return Err(Error::Invalid("a requirement neither a namespace nor an extension name"));
        }
        let m = out.len();
        if m > 0 && !wire::key_lt(out[m - 1].as_str().as_bytes(), s.as_str().as_bytes()) {
            return Err(Error::Invalid("requirements not in strictly ascending order"));
        }
        out.push(s);
        proof {
            k = k + 1;
        }
    }
    proof {
        assert(view_items(orig) =~= strings(out@).map_values(|c: Seq<char>| text_sv(c)));
    }
    Ok(out)
}

/// One decoded object matches `x` at every depth at which `x` is well formed.
pub open spec fn decodes_to(x: SValue, o: SObject) -> bool {
    forall|d: nat| #[trigger] wf(x, d) ==> x == object_sv(o)
}

/// The objects of a `solve`'s `objects`, in the order given.
fn objects_from_value(value: Value) -> (r: Result<Vec<Object>, Error>)
    ensures
        r matches Ok(os) ==> forall|d: nat| #[trigger]
            wf(view_value(value), d) ==> view_value(value) == objects_sv(view_objects(os@)),
{
    let ghost v = view_value(value);
    let items = wire::to_array(value)?;
    let ghost all = view_items(items@);
    let ghost orig = items@;
    let ghost n = items@.len() as int;
    proof {
        lemma_view_items_index(items@);
    }
    let mut items = wire::reversed(items);
    let mut out: Vec<Object> = Vec::new();
    let ghost mut k: int = 0;
    loop
        invariant
            0 <= k <= n,
            all.len() == n,
            orig.len() == n,
            v == SValue::Array(all),
            forall|j: int| 0 <= j < n ==> #[trigger] all[j] == view_value(orig[j]),
            items@ == orig.subrange(k, n).reverse(),
            out@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] decodes_to(all[j], out@[j]@),
        ensures
            k == n,
        decreases n - k,
    {
        let item = match items.pop() {
            Some(x) => x,
            None => {
                proof {
                    assert(orig.subrange(k, n).len() == 0);
                }
                break;
            },
        };
        proof {
            assert(orig.subrange(k, n).reverse().last() == orig[k]);
            assert(items@ =~= orig.subrange(k + 1, n).reverse());
        }
        let o = Object::from_value(item)?;
        proof {
            assert(decodes_to(all[k], o@));
        }
        out.push(o);
        proof {
            k = k + 1;
        }
    }
    proof {
        assert forall|d: nat| #[trigger] wf(v, d) implies v == objects_sv(view_objects(out@)) by {
            lemma_wf_items_index(all, (d - 1) as nat);
            assert forall|j: int| 0 <= j < n implies all[j] == object_sv(view_objects(out@)[j]) by {
                assert(decodes_to(all[j], out@[j]@));
                assert(wf(all[j], (d - 1) as nat));
            }
            assert(all =~= view_objects(out@).map_values(|o: SObject| object_sv(o)));
        }
    }
    Ok(out)
}

/// `objects` as a value.
fn objects_to_value(os: &[Object]) -> (v: Value)
    ensures
        view_value(v) == objects_sv(view_objects(os@)),
{
    let mut items: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    while i < os.len()
        invariant
            i <= os.len(),
            items@.len() == i,
            forall|j: int| 0 <= j < i ==> view_value(#[trigger] items@[j]) == object_sv(os@[j]@),
        decreases os.len() - i,
    {
        items.push(os[i].to_value());
        i = i + 1;
    }
    proof {
        lemma_view_items_index(items@);
        assert(view_items(items@) =~= view_objects(os@).map_values(|o: SObject| object_sv(o)));
    }
    Value::Array(items)
}

/// Whether `objects` ascend strictly by content hash, and each is reachable from `goal`.
#[verifier::external_body]
fn carried(goal: &Goal, objects: &[Object]) -> bool {
    ascending_and_reached(Object::Goal(goal.clone()).links(), objects)
}

/// Whether `objects` ascend strictly by content hash, and each is reachable from `result`, which
/// is then an object if there are any.
#[verifier::external_body]
fn carried_by(result: &Outcome, objects: &[Object]) -> bool {
    ascending_and_reached(result_links(result), objects)
}

/// The objects carried under `ov`, the value of `objects`, if any: never an empty array.
fn carried_from(ov: Option<Value>) -> (r: Result<Vec<Object>, Error>)
    ensures
        r matches Ok(os) ==> {
            &&& ov is Some <==> os@.len() > 0
            &&& ov matches Some(x) ==> forall|d: nat| #[trigger]
                wf(view_value(x), d) ==> view_value(x) == objects_sv(view_objects(os@))
        },
{
    match ov {
        Some(x) => {
            let os = objects_from_value(x)?;
            if os.is_empty() {
                return Err(Error::Invalid("`objects` is empty"));
            }
            Ok(os)
        },
        None => Ok(Vec::new()),
    }
}

impl Payload {
    fn from_value(value: Value) -> (r: Result<Payload, Error>)
        ensures
            r matches Ok(p) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> view_value(value) == payload_sv(p@),
    {
        let ghost v = view_value(value);
        let (kind, f) = Fields::any(value)?;
        let ghost orig = f.orig@;
        let ghost rest = f@;
        proof {
            lemma_message_keys();
            assert forall|t: int|
                #[trigger] first(orig, utf8("type"), t) && orig[t].1 == text_sv(kind@) implies rest
                    == orig.remove(t) by {}
        }
        if wire::str_eq(kind.as_str(), "solve") {
            Payload::solve(f, Ghost(v))
        } else if wire::str_eq(kind.as_str(), "fetch") {
            Payload::fetch(f, Ghost(v))
        } else if wire::str_eq(kind.as_str(), "response") {
            Payload::response(f, Ghost(v))
        } else if wire::is_extension_name(kind.as_str().as_bytes()) {
            proof {
                reveal(payload_sv);
                lemma_extension_entries(v, orig, rest, kind@);
            }
            Ok(Payload::Call(Call::Extension(Extension::from_fields(kind, f))))
        } else {
            let o = Object::from_message_fields(kind.as_str(), f)?;
            proof {
                reveal(payload_sv);
            }
            Ok(Payload::Object(o))
        }
    }

    #[verifier::spinoff_prover]
    fn solve(mut f: Fields, Ghost(v): Ghost<SValue>) -> (r: Result<Payload, Error>)
        requires
            f.inv(),
            v == SValue::Map(f.orig@),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("solve"@))),
        ensures
            r matches Ok(p) ==> forall|d: nat| #[trigger] wf(v, d) ==> v == payload_sv(p@),
    {
        let ghost orig = f.orig@;
        let gv = f.required("goal")?;
        let ghost goal_v = view_value(gv);
        let goal = Goal::from_value(gv)?;
        let ov = f.optional("objects");
        let ghost carries = ov is Some;
        let ghost objects_v = if carries {
            view_value(ov->Some_0)
        } else {
            SValue::Array(seq![])
        };
        let objects = carried_from(ov)?;
        f.finish()?;
        if !carried(&goal, objects.as_slice()) {
            return Err(
                Error::Invalid(
                    "a carried object out of order, repeated, or not reachable from the goal",
                ),
            );
        }
        let s = Solve { goal, objects };
        let p = Payload::Call(Call::Solve(s));
        proof {
            reveal(payload_sv);
            assert forall|d: nat| #[trigger] wf(v, d) implies v == payload_sv(p@) by {
                lemma_solve_value(orig, s@, goal_v, objects_v, carries, d);
            }
        }
        Ok(p)
    }

    fn fetch(mut f: Fields, Ghost(v): Ghost<SValue>) -> (r: Result<Payload, Error>)
        requires
            f.inv(),
            v == SValue::Map(f.orig@),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("fetch"@))),
        ensures
            r matches Ok(p) ==> forall|d: nat| #[trigger] wf(v, d) ==> v == payload_sv(p@),
    {
        let ghost orig = f.orig@;
        proof {
            lemma_message_keys();
        }
        let hash = wire::to_hash(&f.required("hash")?)?;
        f.finish()?;
        let p = Payload::Call(Call::Fetch(hash));
        proof {
            let c = seq![(utf8("hash"), hash_sv(hash)), (utf8("type"), text_sv("fetch"@))];
            reveal(payload_sv);
            assert forall|d: nat| #[trigger] wf(v, d) implies v == payload_sv(p@) by {
                lemma_map_is(orig, c, d);
            }
        }
        Ok(p)
    }

    fn response(mut f: Fields, Ghost(v): Ghost<SValue>) -> (r: Result<Payload, Error>)
        requires
            f.inv(),
            v == SValue::Map(f.orig@),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("response"@))),
        ensures
            r matches Ok(p) ==> forall|d: nat| #[trigger] wf(v, d) ==> v == payload_sv(p@),
    {
        let ghost orig = f.orig@;
        proof {
            lemma_message_keys();
        }
        let request = wire::to_hash(&f.required("request")?)?;
        let ov = f.required("result")?;
        let ghost result_v = view_value(ov);
        let result = Outcome::from_value(ov)?;
        let xv = f.optional("objects");
        let ghost carries = xv is Some;
        let ghost objects_v = if carries {
            view_value(xv->Some_0)
        } else {
            SValue::Array(seq![])
        };
        let objects = carried_from(xv)?;
        f.finish()?;
        if !carried_by(&result, objects.as_slice()) {
            return Err(
                Error::Invalid(
                    "a carried object out of order, repeated, or not reachable from the result",
                ),
            );
        }
        let answer = Response { request, result, objects };
        let p = Payload::Response(answer);
        proof {
            reveal(payload_sv);
            assert forall|d: nat| #[trigger] wf(v, d) implies v == payload_sv(p@) by {
                lemma_response_value(orig, answer@, result_v, objects_v, carries, d);
            }
        }
        Ok(p)
    }
}

impl Outcome {
    fn failure(mut f: Fields, Ghost(v): Ghost<SValue>) -> (r: Result<Outcome, Error>)
        requires
            f.inv(),
            v == SValue::Map(f.orig@),
            f.taken@ == 1,
            f.orig@.contains((utf8("type"), text_sv("failure"@))),
        ensures
            r matches Ok(o) ==> forall|d: nat| #[trigger] wf(v, d) ==> v == outcome_sv(o@),
    {
        let ghost orig = f.orig@;
        proof {
            lemma_failure_keys();
        }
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
        f.finish()?;
        let o = Outcome::Failure(Failure { reason, detail });
        proof {
            reveal(outcome_sv);
            let c = outcome_sv(o@)->Map_0;
            assert forall|d: nat| #[trigger] wf(v, d) implies v == outcome_sv(o@) by {
                lemma_map_is(orig, c, d);
            }
        }
        Ok(o)
    }

    pub(crate) fn from_value(value: Value) -> (r: Result<Outcome, Error>)
        ensures
            r matches Ok(o) ==> forall|d: nat| #[trigger]
                wf(view_value(value), d) ==> view_value(value) == outcome_sv(o@),
    {
        reveal(outcome_sv);
        let ghost v = view_value(value);
        let (kind, f) = Fields::any(value)?;
        let ghost orig = f.orig@;
        let ghost rest = f@;
        proof {
            lemma_message_keys();
            assert forall|t: int|
                #[trigger] first(orig, utf8("type"), t) && orig[t].1 == text_sv(kind@) implies rest
                    == orig.remove(t) by {}
        }
        let outcome = if wire::str_eq(kind.as_str(), "not_found") {
            f.finish()?;
            proof {
                assert(orig.len() == 1);
                assert(orig.contains((utf8("type"), text_sv("not_found"@))));
                assert(orig =~= seq![(utf8("type"), text_sv("not_found"@))]);
            }
            Outcome::NotFound
        } else if wire::str_eq(kind.as_str(), "failure") {
            return Outcome::failure(f, Ghost(v));
        } else if wire::is_extension_name(kind.as_str().as_bytes()) {
            proof {
                lemma_extension_entries(v, orig, rest, kind@);
            }
            return Ok(Outcome::Extension(Extension::from_fields(kind, f)));
        } else {
            return Ok(Outcome::Object(Object::from_message_fields(kind.as_str(), f)?));
        };
        Ok(outcome)
    }
}

fn namespace(value: Value) -> (r: Result<String, Error>)
    ensures
        r matches Ok(s) ==> view_value(value) == text_sv(s@),
{
    let s = wire::to_text(value)?;
    if !wire::is_namespace(s.as_str().as_bytes()) {
        return Err(Error::Invalid("not an extension namespace"));
    }
    Ok(s)
}

// ---------------------------------------------------------------------------------------
// Decoding gives back the value

proof fn lemma_solve_keys()
    ensures
        key_lt(utf8("goal"), utf8("type")),
        key_lt(utf8("type"), utf8("objects")),
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("goal");
    reveal_strlit("type");
    reveal_strlit("objects");
    assert(is_ascii("goal"));
    assert(is_ascii("type"));
    assert(is_ascii("objects"));
    assert(utf8("goal") =~= seq![103u8, 111, 97, 108]);
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("objects") =~= seq![111u8, 98, 106, 101, 99, 116, 115]);
    lemma_short_key_lt(utf8("goal"), utf8("type"));
    lemma_short_key_lt(utf8("type"), utf8("objects"));
}

/// A well-formed `solve` map with a goal, and objects if it carries any, is that `solve`.
proof fn lemma_solve_value(
    orig: Seq<(Seq<u8>, SValue)>,
    s: SSolve,
    goal_v: SValue,
    objects_v: SValue,
    carries: bool,
    d: nat,
)
    requires
        wf(SValue::Map(orig), d),
        orig.contains((utf8("goal"), goal_v)),
        orig.contains((utf8("type"), text_sv("solve"@))),
        forall|e: nat| #[trigger] wf(goal_v, e) ==> goal_v == goal_sv(s.goal),
        carries ==> orig.contains((utf8("objects"), objects_v)),
        carries ==> forall|e: nat| #[trigger] wf(objects_v, e) ==> objects_v == objects_sv(s.objects),
        carries <==> s.objects.len() > 0,
        orig.len() == if carries { 3int } else { 2int },
    ensures
        orig == solve_entries(s),
{
    lemma_solve_keys();
    lemma_entry_wf(orig, utf8("goal"), goal_v, d);
    if carries {
        lemma_entry_wf(orig, utf8("objects"), objects_v, d);
    }
    lemma_map_is(orig, solve_entries(s), d);
}

/// `lemma_solve_value` for a `response`.
proof fn lemma_response_value(
    orig: Seq<(Seq<u8>, SValue)>,
    r: SResponse,
    result_v: SValue,
    objects_v: SValue,
    carries: bool,
    d: nat,
)
    requires
        wf(SValue::Map(orig), d),
        orig.contains((utf8("request"), hash_sv(r.request))),
        orig.contains((utf8("result"), result_v)),
        orig.contains((utf8("type"), text_sv("response"@))),
        forall|e: nat| #[trigger] wf(result_v, e) ==> result_v == outcome_sv(r.result),
        carries ==> orig.contains((utf8("objects"), objects_v)),
        carries ==> forall|e: nat| #[trigger] wf(objects_v, e) ==> objects_v == objects_sv(r.objects),
        carries <==> r.objects.len() > 0,
        orig.len() == if carries { 4int } else { 3int },
    ensures
        orig == response_entries(r),
{
    lemma_message_keys();
    lemma_response_keys();
    lemma_entry_wf(orig, utf8("result"), result_v, d);
    if carries {
        lemma_entry_wf(orig, utf8("objects"), objects_v, d);
    }
    lemma_map_is(orig, response_entries(r), d);
}

proof fn lemma_response_keys()
    ensures
        key_lt(utf8("type"), utf8("objects")),
        key_lt(utf8("result"), utf8("objects")),
        key_lt(utf8("objects"), utf8("request")),
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("type");
    reveal_strlit("result");
    reveal_strlit("objects");
    reveal_strlit("request");
    assert(is_ascii("type"));
    assert(is_ascii("result"));
    assert(is_ascii("objects"));
    assert(is_ascii("request"));
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("result") =~= seq![114u8, 101, 115, 117, 108, 116]);
    assert(utf8("objects") =~= seq![111u8, 98, 106, 101, 99, 116, 115]);
    assert(utf8("request") =~= seq![114u8, 101, 113, 117, 101, 115, 116]);
    lemma_short_key_lt(utf8("type"), utf8("objects"));
    lemma_short_key_lt(utf8("result"), utf8("objects"));
    lemma_short_key_lt(utf8("objects"), utf8("request"));
    assert(seq_lt(utf8("objects"), utf8("request")));
}

proof fn lemma_failure_keys()
    ensures
        key_lt(utf8("type"), utf8("detail")),
        key_lt(utf8("detail"), utf8("reason")),
        key_lt(utf8("type"), utf8("reason")),
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("type");
    reveal_strlit("detail");
    reveal_strlit("reason");
    assert(is_ascii("type"));
    assert(is_ascii("detail"));
    assert(is_ascii("reason"));
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("detail") =~= seq![100u8, 101, 116, 97, 105, 108]);
    assert(utf8("reason") =~= seq![114u8, 101, 97, 115, 111, 110]);
    lemma_short_key_lt(utf8("type"), utf8("detail"));
    lemma_short_key_lt(utf8("detail"), utf8("reason"));
    lemma_short_key_lt(utf8("type"), utf8("reason"));
    assert(seq_lt(utf8("detail"), utf8("reason")));
}

proof fn lemma_message_keys()
    ensures
        key_lt(utf8("ext"), utf8("type")),
        key_lt(utf8("type"), utf8("nonce")),
        key_lt(utf8("nonce"), utf8("payload")),
        key_lt(utf8("payload"), utf8("version")),
        key_lt(utf8("version"), utf8("required")),
        key_lt(utf8("goal"), utf8("type")),
        key_lt(utf8("hash"), utf8("type")),
        key_lt(utf8("type"), utf8("result")),
        key_lt(utf8("result"), utf8("request")),
        key_lt(utf8("type"), utf8("detail")),
        key_lt(utf8("detail"), utf8("reason")),
        key_lt(utf8("type"), utf8("reason")),
{
    broadcast use vstd::string::group_string_axioms;

    reveal_strlit("ext");
    reveal_strlit("type");
    reveal_strlit("nonce");
    reveal_strlit("payload");
    reveal_strlit("version");
    reveal_strlit("required");
    reveal_strlit("goal");
    reveal_strlit("hash");
    reveal_strlit("result");
    reveal_strlit("request");
    reveal_strlit("detail");
    reveal_strlit("reason");
    assert(is_ascii("ext"));
    assert(is_ascii("type"));
    assert(is_ascii("nonce"));
    assert(is_ascii("payload"));
    assert(is_ascii("version"));
    assert(is_ascii("required"));
    assert(is_ascii("goal"));
    assert(is_ascii("hash"));
    assert(is_ascii("result"));
    assert(is_ascii("request"));
    assert(is_ascii("detail"));
    assert(is_ascii("reason"));
    assert(utf8("ext") =~= seq![101u8, 120, 116]);
    assert(utf8("type") =~= seq![116u8, 121, 112, 101]);
    assert(utf8("nonce") =~= seq![110u8, 111, 110, 99, 101]);
    assert(utf8("payload") =~= seq![112u8, 97, 121, 108, 111, 97, 100]);
    assert(utf8("version") =~= seq![118u8, 101, 114, 115, 105, 111, 110]);
    assert(utf8("required") =~= seq![114u8, 101, 113, 117, 105, 114, 101, 100]);
    assert(utf8("goal") =~= seq![103u8, 111, 97, 108]);
    assert(utf8("hash") =~= seq![104u8, 97, 115, 104]);
    assert(utf8("result") =~= seq![114u8, 101, 115, 117, 108, 116]);
    assert(utf8("request") =~= seq![114u8, 101, 113, 117, 101, 115, 116]);
    assert(utf8("detail") =~= seq![100u8, 101, 116, 97, 105, 108]);
    assert(utf8("reason") =~= seq![114u8, 101, 97, 115, 111, 110]);
    lemma_short_key_lt(utf8("ext"), utf8("type"));
    lemma_short_key_lt(utf8("type"), utf8("nonce"));
    lemma_short_key_lt(utf8("nonce"), utf8("payload"));
    lemma_short_key_lt(utf8("payload"), utf8("version"));
    lemma_short_key_lt(utf8("version"), utf8("required"));
    lemma_short_key_lt(utf8("goal"), utf8("type"));
    lemma_short_key_lt(utf8("hash"), utf8("type"));
    lemma_short_key_lt(utf8("type"), utf8("result"));
    lemma_short_key_lt(utf8("result"), utf8("request"));
    lemma_short_key_lt(utf8("type"), utf8("detail"));
    lemma_short_key_lt(utf8("detail"), utf8("reason"));
    lemma_short_key_lt(utf8("type"), utf8("reason"));
    assert(seq_lt(utf8("payload"), utf8("version")));
    assert(seq_lt(utf8("detail"), utf8("reason")));
}

/// Entries whose keys ascend one to the next are sorted.
proof fn lemma_sorted_keys(c: Seq<(Seq<u8>, SValue)>)
    requires
        forall|i: int| 0 <= i < c.len() - 1 ==> key_lt(#[trigger] c[i].0, c[i + 1].0),
    ensures
        sorted_by(c, entry_lt()),
{
    lemma_entry_lt_strict();
    assert forall|i: int| 0 <= i < c.len() - 1 implies #[trigger] entry_lt()(c[i], c[i + 1]) by {}
    lemma_sorted_by_chain(c, entry_lt());
}

/// A value's entry is well formed one level down.
proof fn lemma_entry_wf(orig: Seq<(Seq<u8>, SValue)>, k: Seq<u8>, x: SValue, d: nat)
    requires
        wf(SValue::Map(orig), d),
        orig.contains((k, x)),
    ensures
        wf(x, (d - 1) as nat),
{
    lemma_wf_entries_index(orig, (d - 1) as nat);
    let i = choose|i: int| 0 <= i < orig.len() && orig[i] == (k, x);
    assert(wf(orig[i].1, (d - 1) as nat));
}

/// A well-formed map with each of the entries of `c`, and no more, is `c`.
proof fn lemma_map_is(orig: Seq<(Seq<u8>, SValue)>, c: Seq<(Seq<u8>, SValue)>, d: nat)
    requires
        wf(SValue::Map(orig), d),
        orig.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> orig.contains(#[trigger] c[i]),
        forall|i: int| 0 <= i < c.len() - 1 ==> key_lt(#[trigger] c[i].0, c[i + 1].0),
    ensures
        orig == c,
{
    lemma_wf_entries_sorted(orig, (d - 1) as nat);
    lemma_sorted_keys(c);
    lemma_entries_determined(orig, c);
}

proof fn lemma_envelope_value(
    orig: Seq<(Seq<u8>, SValue)>,
    e: SEnvelope,
    payload_v: SValue,
    ext_v: SValue,
    required_v: SValue,
    d: nat,
)
    requires
        wf(SValue::Map(orig), d),
        orig.len() == 6,
        orig.contains((utf8("ext"), ext_v)),
        orig.contains((utf8("type"), text_sv("envelope"@))),
        orig.contains((utf8("nonce"), SValue::Bytes(e.nonce))),
        orig.contains((utf8("payload"), payload_v)),
        orig.contains((utf8("version"), SValue::Uint(VERSION as nat))),
        orig.contains((utf8("required"), required_v)),
        forall|d: nat| #[trigger] wf(payload_v, d) ==> payload_v == payload_sv(e.payload),
        ext_v is Map,
        sorted_by(ext_v->Map_0, entry_lt()) ==> ext_v == ext_sv(e.ext),
        required_v == required_sv(e.required),
    ensures
        orig == envelope_entries(e),
{
    lemma_entry_wf(orig, utf8("payload"), payload_v, d);
    lemma_entry_wf(orig, utf8("ext"), ext_v, d);
    lemma_wf_entries_sorted(ext_v->Map_0, (d - 2) as nat);
    lemma_envelope_keys(e);
    lemma_map_is(orig, envelope_entries(e), d);
}

proof fn lemma_envelope_keys(e: SEnvelope)
    ensures
        forall|i: int|
            0 <= i < envelope_entries(e).len() - 1 ==> key_lt(
                #[trigger] envelope_entries(e)[i].0,
                envelope_entries(e)[i + 1].0,
            ),
{
    lemma_message_keys();
    let c = envelope_entries(e);
    assert forall|i: int| 0 <= i < c.len() - 1 implies key_lt(#[trigger] c[i].0, c[i + 1].0) by {
        if i == 0 {
        } else if i == 1 {
        } else if i == 2 {
        } else if i == 3 {
        } else {
        }
    }
}

/// A sorted map is its entry `t` put back into the others.
proof fn lemma_with_entry_remove(es: Seq<(Seq<u8>, SValue)>, t: int)
    requires
        sorted_by(es, entry_lt()),
        0 <= t < es.len(),
    ensures
        with_entry(es.remove(t), es[t]) == es,
    decreases t,
{
    let rest = es.remove(t);
    if t == 0 {
        assert(rest =~= es.drop_first());
        if rest.len() == 0 {
            assert(es =~= seq![es[0]]);
        } else {
            assert(entry_lt()(es[0], es[1]));
            assert(seq![es[0]] + rest =~= es);
        }
    } else {
        let tail = es.drop_first();
        assert(sorted_by(tail, entry_lt())) by {
            assert forall|i: int, j: int| 0 <= i < j < tail.len() implies #[trigger] entry_lt()(
                tail[i],
                tail[j],
            ) by {
                assert(entry_lt()(es[i + 1], es[j + 1]));
            }
        }
        lemma_with_entry_remove(tail, t - 1);
        assert(tail[t - 1] == es[t]);
        assert(rest[0] == es[0]);
        assert(rest.drop_first() =~= tail.remove(t - 1));
        assert(entry_lt()(es[0], es[t]));
        lemma_seq_lt_asymmetric(enc_key(es[0].0), enc_key(es[t].0));
        assert(!key_lt(es[t].0, rest[0].0));
        assert(seq![es[0]] + tail =~= es);
    }
}

/// An extension's call or result is its fields with its `type` put back.
proof fn lemma_extension_entries(
    v: SValue,
    orig: Seq<(Seq<u8>, SValue)>,
    rest: Seq<(Seq<u8>, SValue)>,
    kind: Seq<char>,
)
    requires
        v == SValue::Map(orig),
        orig.contains((utf8("type"), text_sv(kind))),
        forall|t: int|
            #[trigger] first(orig, utf8("type"), t) && orig[t].1 == text_sv(kind) ==> rest
                == orig.remove(t),
    ensures
        forall|d: nat| #[trigger]
            wf(v, d) ==> v == extension_sv(SExtension { kind, fields: rest }),
{
    assert forall|d: nat| #[trigger] wf(v, d) implies v == extension_sv(
        SExtension { kind, fields: rest },
    ) by {
        lemma_wf_entries_sorted(orig, (d - 1) as nat);
        let i = choose|i: int| 0 <= i < orig.len() && orig[i] == (utf8("type"), text_sv(kind));
        assert forall|j: int| 0 <= j < i implies orig[j].0 != utf8("type") by {
            assert(entry_lt()(orig[j], orig[i]));
            lemma_seq_lt_irreflexive(enc_key(orig[i].0));
        }
        assert(first(orig, utf8("type"), i));
        lemma_with_entry_remove(orig, i);
    }
}

// ---------------------------------------------------------------------------------------
// Messages as values

/// An envelope as a value. Namespaces are held as their UTF-8 bytes, as map keys are.
pub ghost struct SEnvelope {
    pub nonce: Seq<u8>,
    pub payload: SPayload,
    pub ext: Set<(Seq<u8>, Seq<u8>)>,
    pub required: Seq<Seq<char>>,
}

pub ghost enum SPayload {
    Response(SResponse),
    Call(SCall),
    Object(SObject),
}

pub ghost enum SCall {
    Solve(SSolve),
    Fetch(Hash),
    Extension(SExtension),
}

pub ghost struct SSolve {
    pub goal: SGoal,
    pub objects: Seq<SObject>,
}

pub ghost struct SResponse {
    pub request: Hash,
    pub result: SOutcome,
    pub objects: Seq<SObject>,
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
            Reason::Missing => "missing"@,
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

impl View for Solve {
    type V = SSolve;

    closed spec fn view(&self) -> SSolve {
        SSolve { goal: self.goal@, objects: view_objects(self.objects@) }
    }
}

/// Each object as a value.
pub open spec fn view_objects(os: Seq<Object>) -> Seq<SObject> {
    os.map_values(|o: Object| o@)
}

impl View for Call {
    type V = SCall;

    open spec fn view(&self) -> SCall {
        match self {
            Call::Solve(s) => SCall::Solve(s@),
            Call::Fetch(h) => SCall::Fetch(*h),
            Call::Extension(e) => SCall::Extension(e@),
        }
    }
}

impl View for Response {
    type V = SResponse;

    closed spec fn view(&self) -> SResponse {
        SResponse {
            request: self.request,
            result: self.result@,
            objects: view_objects(self.objects@),
        }
    }
}

impl View for Payload {
    type V = SPayload;

    open spec fn view(&self) -> SPayload {
        match self {
            Payload::Response(r) => SPayload::Response(r@),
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
            required: strings(self.required@),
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

#[verifier::opaque]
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

#[verifier::opaque]
pub open spec fn payload_sv(p: SPayload) -> SValue {
    match p {
        SPayload::Response(r) => SValue::Map(response_entries(r)),
        SPayload::Call(SCall::Solve(s)) => SValue::Map(solve_entries(s)),
        SPayload::Call(SCall::Fetch(h)) => SValue::Map(
            seq![(utf8("hash"), hash_sv(h)), (utf8("type"), text_sv("fetch"@))],
        ),
        SPayload::Call(SCall::Extension(e)) => extension_sv(e),
        SPayload::Object(x) => object_sv(x),
    }
}

/// `objects`: an array of the objects, in the order given.
pub open spec fn objects_sv(os: Seq<SObject>) -> SValue {
    SValue::Array(os.map_values(|o: SObject| object_sv(o)))
}

/// A `solve`'s entries: `objects` only if it carries any.
pub open spec fn solve_entries(s: SSolve) -> Seq<(Seq<u8>, SValue)> {
    if s.objects.len() == 0 {
        seq![(utf8("goal"), goal_sv(s.goal)), (utf8("type"), text_sv("solve"@))]
    } else {
        seq![
            (utf8("goal"), goal_sv(s.goal)),
            (utf8("type"), text_sv("solve"@)),
            (utf8("objects"), objects_sv(s.objects)),
        ]
    }
}

/// A `response`'s entries: `objects` only if it carries any.
pub open spec fn response_entries(r: SResponse) -> Seq<(Seq<u8>, SValue)> {
    if r.objects.len() == 0 {
        seq![
            (utf8("type"), text_sv("response"@)),
            (utf8("result"), outcome_sv(r.result)),
            (utf8("request"), hash_sv(r.request)),
        ]
    } else {
        seq![
            (utf8("type"), text_sv("response"@)),
            (utf8("result"), outcome_sv(r.result)),
            (utf8("objects"), objects_sv(r.objects)),
            (utf8("request"), hash_sv(r.request)),
        ]
    }
}

/// The text of each string.
pub open spec fn strings(q: Seq<String>) -> Seq<Seq<char>> {
    q.map_values(|s: String| s@)
}

/// `required`: an array of its requirements, in the order given.
pub open spec fn required_sv(q: Seq<Seq<char>>) -> SValue {
    SValue::Array(q.map_values(|c: Seq<char>| text_sv(c)))
}

/// `ext`: each namespace's data, in key order.
pub open spec fn ext_sv(ext: Set<(Seq<u8>, Seq<u8>)>) -> SValue {
    SValue::Map(listing_by(ext_entries(ext), entry_lt()))
}

/// Each namespace's data as a map entry.
pub open spec fn ext_entries(ext: Set<(Seq<u8>, Seq<u8>)>) -> Set<(Seq<u8>, SValue)> {
    ext.map(|e: (Seq<u8>, Seq<u8>)| (e.0, SValue::Bytes(e.1)))
}

pub open spec fn envelope_entries(e: SEnvelope) -> Seq<(Seq<u8>, SValue)> {
    seq![
        (utf8("ext"), ext_sv(e.ext)),
        (utf8("type"), text_sv("envelope"@)),
        (utf8("nonce"), SValue::Bytes(e.nonce)),
        (utf8("payload"), payload_sv(e.payload)),
        (utf8("version"), SValue::Uint(VERSION as nat)),
        (utf8("required"), required_sv(e.required)),
    ]
}

pub open spec fn envelope_sv(e: SEnvelope) -> SValue {
    SValue::Map(envelope_entries(e))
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
        Reason::Missing => wire::text("missing"),
        Reason::Extension(s) => wire::text(s.as_str()),
    }
}

impl Outcome {
    pub(crate) fn to_value(&self) -> (v: Value)
        ensures
            view_value(v) == outcome_sv(self@),
    {
        reveal(outcome_sv);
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
        reveal(payload_sv);
        match self {
            Payload::Object(o) => o.to_value(),
            Payload::Call(Call::Solve(s)) => {
                let mut es: Vec<(Vec<u8>, Value)> = Vec::new();
                es.push(entry("goal", s.goal.to_value()));
                es.push(entry("type", wire::text("solve")));
                if !s.objects.is_empty() {
                    es.push(entry("objects", objects_to_value(s.objects.as_slice())));
                }
                proof {
                    lemma_view_entries_index(es@);
                    assert(view_entries(es@) =~= solve_entries(s@));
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
                if !r.objects.is_empty() {
                    es.push(entry("objects", objects_to_value(r.objects.as_slice())));
                }
                es.push(entry("request", wire::hash(&r.request)));
                proof {
                    lemma_view_entries_index(es@);
                    assert(view_entries(es@) =~= response_entries(r@));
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
    let ghost target = ext_entries(string_map_view(ext@));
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

/// `required` as an array.
fn required_value(required: &[String]) -> (v: Value)
    ensures
        view_value(v) == required_sv(strings(required@)),
{
    let mut items: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    while i < required.len()
        invariant
            i <= required@.len(),
            items@.len() == i,
            forall|j: int| 0 <= j < i ==> view_value(#[trigger] items@[j]) == text_sv(required@[j]@),
        decreases required@.len() - i,
    {
        items.push(wire::text(required[i].as_str()));
        i = i + 1;
    }
    proof {
        lemma_view_items_index(items@);
        assert(view_items(items@) =~= strings(required@).map_values(|c: Seq<char>| text_sv(c)));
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
        es.push(entry("required", required_value(self.required.as_slice())));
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

/// Why a requester discards a response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mismatch {
    /// The envelope sent was not a call.
    NotACall,
    /// The response answers some other request.
    OtherRequest,
    /// The result is not one the call allows.
    WrongKind,
    /// A fetched object whose content hash is not the one asked for.
    OtherObject,
    /// An `unsupported` failure whose detail is not a list of requirements in key order, or a
    /// `missing` failure whose detail is absent or not a list of hashes in order.
    Malformed,
}

/// The data an envelope carries in `ext` for the namespace `ns`, as its UTF-8 bytes.
pub open spec fn extension_data(e: SEnvelope, ns: Seq<u8>) -> Option<Seq<u8>> {
    if exists|b: Seq<u8>| #[trigger] e.ext.contains((ns, b)) {
        Some(choose|b: Seq<u8>| #[trigger] e.ext.contains((ns, b)))
    } else {
        None
    }
}

impl Envelope {
    /// The data the extension `namespace` carries.
    pub fn data(&self, namespace: &str) -> (r: Option<&Vec<u8>>)
        ensures
            match extension_data(self@, encode_utf8(namespace@)) {
                Some(b) => r matches Some(v) && v@ == b,
                None => r is None,
            },
    {
        let ghost ns = encode_utf8(namespace@);
        match string_map_get(&self.ext, namespace) {
            Some(v) => {
                proof {
                    assert(self@.ext.contains((ns, v@)));
                    let c = choose|b: Seq<u8>| #[trigger] self@.ext.contains((ns, b));
                    assert(self@.ext.contains((ns, c)));
                }
                Some(v)
            },
            None => None,
        }
    }
}

// ---------------------------------------------------------------------------------------
// Accepting a response

/// The namespace that qualifies an extension's `type`: the bytes before its first colon.
pub open spec fn qualifier(kind: Seq<u8>) -> Seq<u8> {
    if exists|i: int| #[trigger] first_colon(kind, i) {
        kind.take(choose|i: int| #[trigger] first_colon(kind, i))
    } else {
        kind
    }
}

pub open spec fn first_colon(s: Seq<u8>, i: int) -> bool {
    0 <= i < s.len() && s[i] == b':' && forall|j: int| 0 <= j < i ==> s[j] != b':'
}

/// UTF-8 encodes no character but an ASCII one with an ASCII byte, so one begins there.
proof fn lemma_ascii_char_boundary(bytes: Seq<u8>, k: int)
    requires
        valid_utf8(bytes),
        0 <= k < bytes.len(),
        bytes[k] < 0x80,
    ensures
        is_char_boundary(bytes, k),
    decreases bytes.len(),
{
    if k > 0 {
        let n = length_of_first_scalar(bytes);
        assert(k >= n);
        let rest = pop_first_scalar(bytes);
        assert(rest[k - n] == bytes[k]);
        lemma_ascii_char_boundary(rest, k - n);
    }
}

impl Extension {
    /// The namespace of the `type`, such as `reuse/v1` for `reuse/v1:lookup`.
    pub fn namespace(&self) -> (ns: &str)
        ensures
            encode_utf8(ns@) == qualifier(encode_utf8(self@.kind)),
    {
        let kind = self.kind.as_str();
        let bytes = kind.as_bytes();
        let mut i: usize = 0;
        while i < bytes.len()
            invariant
                i <= bytes.len(),
                bytes@ == encode_utf8(kind@),
                kind@ == self@.kind,
                forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] != b':',
            decreases bytes.len() - i,
        {
            if bytes[i] == b':' {
                proof {
                    encode_utf8_valid_utf8(kind@);
                    lemma_ascii_char_boundary(bytes@, i as int);
                    assert(first_colon(bytes@, i as int));
                    let c = choose|c: int| #[trigger] first_colon(bytes@, c);
                    assert(c == i) by {
                        if c < i {
                            assert(bytes@[c] != b':');
                        } else if c > i {
                            assert(bytes@[i as int] != b':');
                        }
                    }
                }
                return kind.split_at(i).0;
            }
            i = i + 1;
        }
        proof {
            assert forall|c: int| !#[trigger] first_colon(bytes@, c) by {
                if first_colon(bytes@, c) {
                    assert(bytes@[c] != b':');
                }
            }
        }
        kind
    }
}

impl Reason {
    fn is_unsupported(&self) -> (r: bool)
        ensures
            r == (self@ == "unsupported"@),
    {
        proof {
            reveal_strlit("unsupported");
            reveal_strlit("unsolved");
            reveal_strlit("refused");
            reveal_strlit("missing");
            assert("unsolved"@.len() != "unsupported"@.len());
            assert("refused"@.len() != "unsupported"@.len());
            assert("missing"@.len() != "unsupported"@.len());
        }
        match self {
            Reason::Unsupported => true,
            Reason::Extension(s) => wire::str_eq(s.as_str(), "unsupported"),
            _ => false,
        }
    }
}

impl Reason {
    fn is_missing(&self) -> (r: bool)
        ensures
            r == (self@ == "missing"@),
    {
        proof {
            reveal_strlit("unsupported");
            reveal_strlit("unsolved");
            reveal_strlit("refused");
            reveal_strlit("missing");
            assert("unsolved"@.len() != "missing"@.len());
            assert("unsupported"@.len() != "missing"@.len());
            assert("refused"@[0] != "missing"@[0]);
        }
        match self {
            Reason::Missing => true,
            Reason::Extension(s) => wire::str_eq(s.as_str(), "missing"),
            _ => false,
        }
    }
}

/// `detail` is the `missing-detail` that lists `s`: at least one hash, strictly ascending, as a
/// single data item in the core's profile.
pub open spec fn detail_lacks(detail: Seq<u8>, s: Set<Hash>) -> bool {
    &&& listing(s).len() > 0
    &&& wf(hash_set_sv(s), MAX_DEPTH as nat)
    &&& enc(hash_set_sv(s)) == detail
}

pub open spec fn spec_missing_detail(detail: Seq<u8>) -> bool {
    exists|s: Set<Hash>| #[trigger] detail_lacks(detail, s)
}

/// The requirements an `unsupported` failure lists: at least one, each a namespace or an
/// extension name, strictly ascending in key order.
pub open spec fn unsupported_list(q: Seq<Seq<char>>) -> bool {
    &&& q.len() > 0
    &&& forall|i: int| 0 <= i < q.len() ==> spec_requirement(encode_utf8(#[trigger] q[i]))
    &&& forall|i: int|
        0 < i < q.len() ==> key_lt(encode_utf8(q[i - 1]), encode_utf8(#[trigger] q[i]))
}

/// `detail` is the `unsupported-detail` that lists `q`: a single data item in the core's profile.
pub open spec fn detail_lists(detail: Seq<u8>, q: Seq<Seq<char>>) -> bool {
    &&& unsupported_list(q)
    &&& wf(required_sv(q), MAX_DEPTH as nat)
    &&& enc(required_sv(q)) == detail
}

pub open spec fn spec_unsupported_detail(detail: Seq<u8>) -> bool {
    exists|q: Seq<Seq<char>>| #[trigger] detail_lists(detail, q)
}

impl Failure {
    /// The content hashes a `missing` failure lists, ascending: an error if it has no detail or
    /// its detail is not a non-empty list of hashes in strictly ascending order. `None` for any
    /// other reason.
    pub fn lacks(&self) -> (r: Option<Result<BTreeSet<Hash>, Error>>)
        ensures
            self@.reason != "missing"@ ==> r is None,
            self@.reason == "missing"@ ==> match self@.detail {
                None => r matches Some(Err(_)),
                Some(d) => {
                    &&& r matches Some(x)
                    &&& (x is Ok <==> spec_missing_detail(d))
                    &&& (x matches Ok(s) ==> detail_lacks(d, s@))
                },
            },
    {
        if !self.reason.is_missing() {
            return None;
        }
        match &self.detail {
            None => Some(Err(Error::Invalid("a `missing` failure without a detail"))),
            Some(detail) => Some(missing_detail(detail.as_slice())),
        }
    }

    /// The requirements an `unsupported` failure lists: none if it has no detail, and an error if
    /// its detail is not a list of requirements in key order. `None` for any other reason.
    pub fn not_understood(&self) -> (r: Option<Result<Vec<String>, Error>>)
        ensures
            self@.reason != "unsupported"@ ==> r is None,
            self@.reason == "unsupported"@ ==> match self@.detail {
                None => r matches Some(Ok(q)) && q@.len() == 0,
                Some(d) => {
                    &&& r matches Some(x)
                    &&& (x is Ok <==> spec_unsupported_detail(d))
                    &&& (x matches Ok(q) ==> detail_lists(d, strings(q@)))
                },
            },
    {
        if !self.reason.is_unsupported() {
            return None;
        }
        match &self.detail {
            None => Some(Ok(Vec::new())),
            Some(detail) => Some(unsupported_detail(detail.as_slice())),
        }
    }
}

fn missing_detail(detail: &[u8]) -> (r: Result<BTreeSet<Hash>, Error>)
    ensures
        r is Ok <==> spec_missing_detail(detail@),
        r matches Ok(s) ==> detail_lacks(detail@, s@),
{
    let ghost conforming = spec_missing_detail(detail@);
    let ghost s0 = choose|s: Set<Hash>| #[trigger] detail_lacks(detail@, s);
    let value = match decode_value(detail) {
        Ok(v) => v,
        Err(err) => {
            proof {
                if conforming {
                    assert(detail_lacks(detail@, s0));
                }
            }
            return Err(err);
        },
    };
    let ghost v = view_value(value);
    proof {
        if conforming {
            assert(detail_lacks(detail@, s0));
            theorem_injective(v, hash_set_sv(s0));
        }
    }
    let empty = match &value {
        Value::Array(items) => items.is_empty(),
        _ => false,
    };
    if empty {
        proof {
            if conforming {
                lemma_view_items_index(value->Array_0@);
                assert(v == hash_set_sv(s0));
            }
        }
        return Err(Error::Invalid("an empty `missing` detail"));
    }
    let set = wire::to_hash_set(value)?;
    proof {
        assert(v == hash_set_sv(set@));
        assert(detail_lacks(detail@, set@));
    }
    Ok(set)
}

fn unsupported_detail(detail: &[u8]) -> (r: Result<Vec<String>, Error>)
    ensures
        r is Ok <==> spec_unsupported_detail(detail@),
        r matches Ok(q) ==> detail_lists(detail@, strings(q@)),
{
    let ghost conforming = spec_unsupported_detail(detail@);
    let ghost q0 = choose|q: Seq<Seq<char>>| #[trigger] detail_lists(detail@, q);
    let value = match decode_value(detail) {
        Ok(v) => v,
        Err(err) => {
            proof {
                if conforming {
                    assert(detail_lists(detail@, q0));
                    assert(enc(required_sv(q0)) == detail@);
                }
            }
            return Err(err);
        },
    };
    let ghost v = view_value(value);
    proof {
        if conforming {
            assert(detail_lists(detail@, q0));
            theorem_injective(v, required_sv(q0));
        }
    }
    let items = match value {
        Value::Array(items) => items,
        _ => {
            return Err(Error::Invalid("an `unsupported` detail that isn't an array"));
        },
    };
    let ghost orig = items@;
    let ghost all = view_items(items@);
    let ghost n = items@.len() as int;
    proof {
        lemma_view_items_index(items@);
        if conforming {
            assert(all =~= q0.map_values(|c: Seq<char>| text_sv(c)));
        }
    }
    if items.is_empty() {
        return Err(Error::Invalid("an empty `unsupported` detail"));
    }
    let mut items = wire::reversed(items);
    let mut out: Vec<String> = Vec::new();
    let ghost mut k: int = 0;
    loop
        invariant
            0 <= k <= n,
            n > 0,
            all.len() == n,
            orig.len() == n,
            v == SValue::Array(all),
            wf(v, MAX_DEPTH as nat),
            enc(v) == detail@,
            forall|j: int| 0 <= j < n ==> #[trigger] all[j] == view_value(orig[j]),
            items@ == orig.subrange(k, n).reverse(),
            out@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] all[j] == text_sv(out@[j]@),
            forall|j: int| 0 <= j < k ==> spec_requirement(encode_utf8(#[trigger] out@[j]@)),
            forall|j: int|
                0 < j < k ==> key_lt(encode_utf8(out@[j - 1]@), encode_utf8(#[trigger] out@[j]@)),
            conforming == spec_unsupported_detail(detail@),
            conforming ==> v == required_sv(q0) && q0.len() == n && detail_lists(detail@, q0),
            conforming ==> forall|j: int| 0 <= j < n ==> #[trigger] all[j] == text_sv(q0[j]),
            conforming ==> forall|j: int| 0 <= j < k ==> #[trigger] out@[j]@ == q0[j],
        ensures
            k == n,
        decreases n - k,
    {
        let item = match items.pop() {
            Some(x) => x,
            None => {
                proof {
                    assert(orig.subrange(k, n).len() == 0);
                }
                break;
            },
        };
        proof {
            assert(orig.subrange(k, n).reverse().last() == orig[k]);
            assert(items@ =~= orig.subrange(k + 1, n).reverse());
            if conforming {
                assert(all[k] == text_sv(q0[k]));
                assert(view_value(item) == text_sv(q0[k]));
            }
        }
        let s = wire::to_text(item)?;
        proof {
            if conforming {
                assert(s@ == q0[k]);
            }
        }
        if !wire::is_namespace(s.as_str().as_bytes()) && !wire::is_extension_name(
            s.as_str().as_bytes(),
        ) {
            proof {
                if conforming {
                    assert(spec_requirement(encode_utf8(q0[k])));
                }
            }
            return Err(Error::Invalid("a requirement neither a namespace nor an extension name"));
        }
        let m = out.len();
        if m > 0 && !wire::key_lt(out[m - 1].as_str().as_bytes(), s.as_str().as_bytes()) {
            proof {
                if conforming {
                    assert(out@[m - 1]@ == q0[k - 1]);
                    assert(key_lt(encode_utf8(q0[k - 1]), encode_utf8(q0[k])));
                }
            }
            return Err(Error::Invalid("requirements not in strictly ascending order"));
        }
        out.push(s);
        proof {
            k = k + 1;
        }
    }
    proof {
        assert(view_items(orig) =~= strings(out@).map_values(|c: Seq<char>| text_sv(c)));
        assert(detail_lists(detail@, strings(out@)));
    }
    Ok(out)
}

/// The request hash of a call: the digest of its envelope's encoding.
pub open spec fn request_digest(e: SEnvelope) -> Seq<u8> {
    spec_sha256(enc(envelope_sv(e)))@
}

pub open spec fn object_digest(o: SObject) -> Seq<u8> {
    object_hash(o)
}

/// Why a requester discards `response` to `request`, if it does, as the core specifies: a
/// response to something other than the call, a result the call does not permit, an object
/// other than the one fetched, or a malformed `unsupported` or `missing` failure. An extension result is permitted if its namespace qualifies the call's `type` or is
/// one of the call's extensions.
pub open spec fn spec_accept(request: SEnvelope, response: SResponse) -> Option<Mismatch> {
    match request.payload {
        SPayload::Call(call) => if response.request@ != request_digest(request) {
            Some(Mismatch::OtherRequest)
        } else {
            match response.result {
                SOutcome::Failure(f) => match f.detail {
                    Some(d) => if f.reason == "unsupported"@ && !spec_unsupported_detail(d) {
                        Some(Mismatch::Malformed)
                    } else if f.reason == "missing"@ && !spec_missing_detail(d) {
                        Some(Mismatch::Malformed)
                    } else {
                        None
                    },
                    None => if f.reason == "missing"@ {
                        Some(Mismatch::Malformed)
                    } else {
                        None
                    },
                },
                SOutcome::Extension(x) => {
                    let ns = qualifier(encode_utf8(x.kind));
                    if (call matches SCall::Extension(c) && qualifier(encode_utf8(c.kind)) == ns)
                        || extension_data(request, ns) is Some {
                        None
                    } else {
                        Some(Mismatch::WrongKind)
                    }
                },
                SOutcome::Object(o) => match (call, o) {
                    (SCall::Solve(_), SObject::Construction(_)) => None,
                    (SCall::Fetch(h), _) => if object_digest(o) == h@ {
                        None
                    } else {
                        Some(Mismatch::OtherObject)
                    },
                    _ => Some(Mismatch::WrongKind),
                },
                SOutcome::NotFound => if call is Fetch {
                    None
                } else {
                    Some(Mismatch::WrongKind)
                },
            }
        },
        _ => Some(Mismatch::NotACall),
    }
}

/// The result of `response`, if it is an answer `request` allows. What is accepted still has to
/// be checked before anyone relies on it. An extension result is accepted if its namespace is
/// the call's own or is in the call's `ext`; the extension then checks that it defines that
/// result for that call.
pub fn accept<'a>(request: &Envelope, response: &'a Response) -> (r: Result<&'a Outcome, Mismatch>)
    ensures
        match spec_accept(request@, response@) {
            None => r matches Ok(o) && o@ == response@.result,
            Some(m) => r == Err::<&Outcome, Mismatch>(m),
        },
{
    let call = match &request.payload {
        Payload::Call(call) => call,
        _ => return Err(Mismatch::NotACall),
    };
    if !response.request.eq(&request.request_hash()) {
        return Err(Mismatch::OtherRequest);
    }
    match &response.result {
        Outcome::Failure(f) => {
            if let Some(Err(_)) = f.not_understood() {
                return Err(Mismatch::Malformed);
            }
            if let Some(Err(_)) = f.lacks() {
                return Err(Mismatch::Malformed);
            }
        },
        Outcome::Extension(e) => {
            let ns = e.namespace();
            let own = match call {
                Call::Extension(c) => {
                    let own = c.namespace();
                    proof {
                        encode_utf8_decode_utf8(own@);
                        encode_utf8_decode_utf8(ns@);
                    }
                    wire::str_eq(own, ns)
                },
                _ => false,
            };
            if !own && request.data(ns).is_none() {
                return Err(Mismatch::WrongKind);
            }
        },
        Outcome::Object(o) => match call {
            Call::Solve(_) => match o {
                Object::Construction(_) => {},
                _ => return Err(Mismatch::WrongKind),
            },
            Call::Fetch(hash) => {
                if !o.content_hash().eq(hash) {
                    return Err(Mismatch::OtherObject);
                }
            },
            Call::Extension(_) => return Err(Mismatch::WrongKind),
        },
        Outcome::NotFound => match call {
            Call::Fetch(_) => {},
            _ => return Err(Mismatch::WrongKind),
        },
    }
    Ok(&response.result)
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

    /// Every field but `type`, in key order.
    pub fn fields(&self) -> &[(Vec<u8>, Value)] {
        &self.fields
    }

    #[cfg(any(
        feature = "exchange",
        feature = "execution",
        feature = "jobs",
        feature = "reuse"
    ))]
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

    #[cfg(any(
        feature = "exchange",
        feature = "execution",
        feature = "jobs",
        feature = "reuse"
    ))]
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
            Reason::Missing => "missing",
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
            required: Vec::new(),
        }
    }

    /// Whether `requirement`, a namespace or an extension name, is one of the message's.
    pub fn is_required(&self, requirement: &str) -> bool {
        self.position(requirement).is_ok()
    }

    /// Adds `requirement`, a namespace or an extension name, to the message's requirements, in
    /// order. A namespace must also be carried in `ext` for the message to be valid.
    pub fn require(&mut self, requirement: &str) {
        if let Err(i) = self.position(requirement) {
            self.required.insert(i, requirement.into());
        }
    }

    /// Removes `requirement` from the message's requirements.
    pub fn unrequire(&mut self, requirement: &str) {
        if let Ok(i) = self.position(requirement) {
            self.required.remove(i);
        }
    }

    fn position(&self, requirement: &str) -> Result<usize, usize> {
        self.required
            .binary_search_by(|r| wire::key_order(r.as_bytes(), requirement.as_bytes()))
    }

    /// Carries `data` for the extension `namespace`, in place of any it carried, and requires
    /// the extension if `required`.
    pub fn insert_extension(&mut self, namespace: String, data: Vec<u8>, required: bool) {
        if required {
            self.require(&namespace);
        } else {
            self.unrequire(&namespace);
        }
        self.ext.insert(namespace, data);
    }

    /// Replaces the data of the extension `namespace`, keeping it required or not as it was.
    pub fn replace_data(&mut self, namespace: String, data: Vec<u8>) {
        self.ext.insert(namespace, data);
    }

    /// Stops carrying the extension `namespace`, and no longer requires it; returns its data.
    pub fn remove_extension(&mut self, namespace: &str) -> Option<Vec<u8>> {
        self.unrequire(namespace);
        self.ext.remove(namespace)
    }

    /// Every extension the message carries, by namespace.
    pub fn extensions(&self) -> impl Iterator<Item = (&String, &Vec<u8>)> {
        self.ext.iter()
    }

    /// The requirements that `understands` does not: if there are any, the receiver answers a
    /// call with `Failure::unsupported` of them, and discards anything else.
    pub fn not_understood(&self, understands: impl Fn(&str) -> bool) -> Vec<&str> {
        self.required
            .iter()
            .map(String::as_str)
            .filter(|r| !understands(r))
            .collect()
    }

    /// The requirements that are not namespaces in `implemented`, nor extension names whose
    /// namespace is in `implemented` and that `understands` accepts, and, for an extension call,
    /// its `type`'s namespace if that is not in `implemented` (core.md, Section 6.5): in key
    /// order, each once.
    pub fn unsupported<'a>(
        &'a self,
        implemented: &[&str],
        understands: impl Fn(&str) -> bool,
    ) -> Vec<&'a str> {
        let mut missing = self.not_understood(|r| match r.split_once(':') {
            None => implemented.contains(&r),
            Some((ns, _)) => implemented.contains(&ns) && understands(r),
        });
        if let Payload::Call(Call::Extension(call)) = &self.payload {
            let ns = call.namespace();
            if !implemented.contains(&ns) {
                let at = missing.binary_search_by(|r| wire::key_order(r.as_bytes(), ns.as_bytes()));
                if let Err(i) = at {
                    missing.insert(i, ns);
                }
            }
        }
        missing
    }
}

impl Failure {
    /// `unsupported`, listing the requirements not understood, if there are any. They must be
    /// in key order, as an envelope's `not_understood` gives them.
    pub fn unsupported(not_understood: &[&str]) -> Failure {
        let detail = (!not_understood.is_empty()).then(|| {
            cbor::encode(&Value::Array(
                not_understood
                    .iter()
                    .map(|r| Value::Text(r.as_bytes().to_vec()))
                    .collect(),
            ))
        });
        Failure {
            reason: Reason::Unsupported,
            detail,
        }
    }
}

impl Failure {
    /// `missing`, listing `hashes` in order, each once. `None` if there are none: a `missing`
    /// failure lists at least one.
    pub fn missing(hashes: impl IntoIterator<Item = Hash>) -> Option<Failure> {
        let hashes: BTreeSet<Hash> = hashes.into_iter().collect();
        (!hashes.is_empty()).then(|| Failure {
            reason: Reason::Missing,
            detail: Some(cbor::encode(&Value::Array(
                hashes
                    .iter()
                    .map(|h| Value::Bytes(h.to_multihash().to_vec()))
                    .collect(),
            ))),
        })
    }
}

impl Solve {
    /// A `solve` for `goal` carrying `objects`, put in order of content hash, each once. An
    /// object not reachable from the goal is an error: a receiver would discard the message.
    pub fn carrying(goal: Goal, objects: Vec<Object>) -> Result<Solve, Error> {
        let (hashes, objects) = in_order(objects);
        if !reached(Object::Goal(goal.clone()).links(), &objects, &hashes) {
            return Err(Error::Invalid(
                "a carried object not reachable from the goal",
            ));
        }
        Ok(Solve { goal, objects })
    }
}

impl Response {
    /// The answer `result` to `request`, carrying `objects`, put in order of content hash, each
    /// once. An object not reachable from the result is an error: a receiver would discard the
    /// message.
    pub fn carrying(
        request: Hash,
        result: Outcome,
        objects: Vec<Object>,
    ) -> Result<Response, Error> {
        let (hashes, objects) = in_order(objects);
        if !reached(result_links(&result), &objects, &hashes) {
            return Err(Error::Invalid(
                "a carried object not reachable from the result",
            ));
        }
        Ok(Response {
            request,
            result,
            objects,
        })
    }
}

/// `objects` in order of content hash, each once, after their hashes.
fn in_order(objects: Vec<Object>) -> (Vec<Hash>, Vec<Object>) {
    let mut keyed: Vec<(Hash, Object)> =
        objects.into_iter().map(|o| (o.content_hash(), o)).collect();
    keyed.sort_by_key(|a| a.0);
    keyed.dedup_by(|a, b| a.0 == b.0);
    keyed.into_iter().unzip()
}

/// What `result` links, if it is an object. Anything else reaches nothing, so carries nothing.
fn result_links(result: &Outcome) -> Vec<Hash> {
    match result {
        Outcome::Object(o) => o.links(),
        _ => Vec::new(),
    }
}

fn ascending_and_reached(links: Vec<Hash>, objects: &[Object]) -> bool {
    let hashes: Vec<Hash> = objects.iter().map(Object::content_hash).collect();
    hashes.windows(2).all(|w| w[0] < w[1]) && reached(links, objects, &hashes)
}

/// Whether each of `objects` (whose content hashes are `hashes`) is reachable: one of `links`, or a
/// link of a reachable one.
fn reached(links: Vec<Hash>, objects: &[Object], hashes: &[Hash]) -> bool {
    let at: BTreeMap<Hash, usize> = hashes.iter().copied().zip(0..).collect();
    let mut done = alloc::vec![false; objects.len()];
    let mut todo = links;
    while let Some(h) = todo.pop() {
        if let Some(&i) = at.get(&h) {
            if !done[i] {
                done[i] = true;
                todo.extend(objects[i].links());
            }
        }
    }
    done.iter().all(|d| *d)
}
