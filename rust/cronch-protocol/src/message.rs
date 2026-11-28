//! The core's messages (spec/core.md, Sections 5 and 6): envelopes, the two calls, their
//! responses, and failures; and the calls and results that extensions define.

// Verified code is written in the subset Verus reasons about, which these lints would rewrite
// out of.
#![allow(clippy::redundant_as_str, clippy::while_let_loop)]

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{decode_value, Goal, Object};
use crate::wire::{self, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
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
    /// A call an extension defines: a failure, or the results its extension defines.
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
    /// A result an extension defines.
    #[cfg_attr(feature = "serde", serde(untagged))]
    Extension(Extension),
}

/// A call or result that an extension defines (spec/core.md, Section 6.5): a map whose `type` is
/// a name qualified by the extension's namespace, such as `reuse/v1:lookup`. The core reads it
/// as an opaque map; the extension's own module reads its fields.
#[derive(Debug, PartialEq, Eq)]
pub struct Extension {
    kind: String,
    /// Every key but `type`.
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
    fn from_value(value: Value) -> Result<Outcome, Error> {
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
    /// A call or result of type `kind` with `fields`, or `None` if `kind` is not an extension
    /// name or a field is `type`. The fields need not be in order.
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

    /// The namespace that qualifies the `type`, such as `reuse/v1`.
    pub fn namespace(&self) -> &str {
        self.kind
            .split_once(':')
            .map_or(self.kind.as_str(), |(ns, _)| ns)
    }

    /// Every field but `type`, in key order.
    pub fn fields(&self) -> &[(Vec<u8>, Value)] {
        &self.fields
    }

    pub(crate) fn to_value(&self) -> Value {
        let mut entries: Vec<(Vec<u8>, Value)> = self
            .fields
            .iter()
            .map(|(k, v)| (k.clone(), wire::clone_value(v)))
            .collect();
        entries.push((b"type".to_vec(), wire::text(&self.kind)));
        wire::owned_map(entries)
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

    pub fn encode(&self) -> Vec<u8> {
        cbor::encode(&self.to_value())
    }

    /// The hash a response to this envelope names in its `request`.
    pub fn request_hash(&self) -> Hash {
        Hash::of(&self.encode())
    }

    /// A namespace in `critical` that is not one of `implemented`: if there is one, the
    /// receiver answers a call with `unsupported`, and discards anything else.
    pub fn unsupported_critical<'a>(&'a self, implemented: &[&str]) -> Option<&'a str> {
        self.critical
            .iter()
            .map(String::as_str)
            .find(|ns| !implemented.contains(ns))
    }

    /// A namespace that the receiver must implement to act on this message and that is not one
    /// of `implemented`: one in `critical`, or the namespace of an extension call. If there is
    /// one, the receiver answers a call with `unsupported`, and discards anything else.
    pub fn unsupported<'a>(&'a self, implemented: &[&str]) -> Option<&'a str> {
        self.unsupported_critical(implemented)
            .or(match &self.payload {
                Payload::Call(Call::Extension(e)) if !implemented.contains(&e.namespace()) => {
                    Some(e.namespace())
                }
                _ => None,
            })
    }

    fn to_value(&self) -> Value {
        let mut critical: Vec<&String> = self.critical.iter().collect();
        critical.sort_by(|a, b| wire::key_order(a.as_bytes(), b.as_bytes()));
        wire::map(vec![
            ("type", wire::text("envelope")),
            ("version", Value::Uint(VERSION)),
            ("nonce", wire::bytes(&self.nonce)),
            ("payload", self.payload.to_value()),
            (
                "ext",
                wire::owned_map(
                    self.ext
                        .iter()
                        .map(|(ns, data)| (ns.as_bytes().to_vec(), wire::bytes(data)))
                        .collect(),
                ),
            ),
            (
                "critical",
                Value::Array(critical.into_iter().map(|ns| wire::text(ns)).collect()),
            ),
        ])
    }
}

impl Payload {
    fn to_value(&self) -> Value {
        match self {
            Payload::Object(o) => o.to_value(),
            Payload::Call(Call::Solve(goal)) => wire::map(vec![
                ("type", wire::text("solve")),
                ("goal", goal.to_value()),
            ]),
            Payload::Call(Call::Fetch(hash)) => wire::map(vec![
                ("type", wire::text("fetch")),
                ("hash", wire::hash(hash)),
            ]),
            Payload::Call(Call::Extension(e)) => e.to_value(),
            Payload::Response(r) => wire::map(vec![
                ("type", wire::text("response")),
                ("request", wire::hash(&r.request)),
                ("result", r.result.to_value()),
            ]),
        }
    }
}

impl Outcome {
    fn to_value(&self) -> Value {
        match self {
            Outcome::Object(o) => o.to_value(),
            Outcome::NotFound => wire::map(vec![("type", wire::text("not_found"))]),
            Outcome::Failure(failure) => {
                let mut entries = vec![
                    ("type", wire::text("failure")),
                    ("reason", wire::text(failure.reason.as_str())),
                ];
                if let Some(detail) = &failure.detail {
                    entries.push(("detail", wire::bytes(detail)));
                }
                wire::map(entries)
            }
            Outcome::Extension(e) => e.to_value(),
        }
    }
}

/// Why a requester discards a response (spec/core.md, Section 6.3).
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
