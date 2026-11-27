//! The core's messages (spec/core.md, Sections 5 and 6): envelopes, the two calls, their
//! responses, and failures.

use crate::cbor::{self, Value};
use crate::error::Error;
use crate::hash::Hash;
use crate::object::{decode_value, Goal, Object};
use crate::wire::{self, Fields};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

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
    tsify(type = "{ type: \"not_found\" } | ({ type: \"failure\" } & Failure) | CronchObject")
)]
pub enum Outcome {
    NotFound,
    Failure(Failure),
    #[cfg_attr(feature = "serde", serde(untagged))]
    Object(Object),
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
    pub fn as_str(&self) -> &str {
        match self {
            Reason::Unsolved => "unsolved",
            Reason::Unsupported => "unsupported",
            Reason::Refused => "refused",
            Reason::Extension(s) => s,
        }
    }

    fn parse(s: String) -> Result<Reason, Error> {
        Ok(match s.as_str() {
            "unsolved" => Reason::Unsolved,
            "unsupported" => Reason::Unsupported,
            "refused" => Reason::Refused,
            _ if wire::is_extension_reason(&s) => Reason::Extension(s),
            _ => return Err(Error::Invalid("not a failure reason")),
        })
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

    /// Reads a message, refusing anything spec/core.md does not allow.
    pub fn decode(bytes: &[u8]) -> Result<Envelope, Error> {
        Envelope::from_value(decode_value(bytes)?)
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

    fn from_value(value: Value) -> Result<Envelope, Error> {
        let mut f = Fields::of(value, "envelope")?;
        // The version first: a later version may change everything else.
        match f.required("version")? {
            Value::Uint(VERSION) => {}
            Value::Uint(v) => return Err(Error::UnsupportedVersion(v)),
            _ => return Err(Error::Invalid("`version` isn't an integer")),
        }
        let nonce = wire::to_bytes(f.required("nonce")?)?;
        if !(NONCE_MIN..=NONCE_MAX).contains(&nonce.len()) {
            return Err(Error::Invalid("a nonce not 16 to 64 bytes long"));
        }
        let payload = Payload::from_value(f.required("payload")?)?;
        let ext = match f.required("ext")? {
            Value::Map(entries) => entries
                .into_iter()
                .map(|(ns, data)| Ok((namespace(Value::Text(ns))?, wire::to_bytes(data)?)))
                .collect::<Result<BTreeMap<_, _>, Error>>()?,
            _ => return Err(Error::Invalid("`ext` isn't a map")),
        };
        let mut critical = BTreeSet::new();
        let mut last: Option<String> = None;
        for item in wire::to_array(f.required("critical")?)? {
            let ns = namespace(item)?;
            if !ext.contains_key(&ns) {
                return Err(Error::Invalid("a critical namespace that `ext` lacks"));
            }
            if let Some(prev) = &last {
                if wire::key_order(prev.as_bytes(), ns.as_bytes()).is_ge() {
                    return Err(Error::Invalid("`critical` not in strictly ascending order"));
                }
            }
            last = Some(ns.clone());
            critical.insert(ns);
        }
        f.finish()?;
        Ok(Envelope {
            nonce,
            payload,
            ext,
            critical,
        })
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
            Payload::Response(r) => wire::map(vec![
                ("type", wire::text("response")),
                ("request", wire::hash(&r.request)),
                ("result", r.result.to_value()),
            ]),
        }
    }

    fn from_value(value: Value) -> Result<Payload, Error> {
        let (kind, mut f) = Fields::any(value)?;
        let payload = match kind.as_str() {
            "solve" => Payload::Call(Call::Solve(Goal::from_value(f.required("goal")?)?)),
            "fetch" => Payload::Call(Call::Fetch(wire::to_hash(f.required("hash")?)?)),
            "response" => Payload::Response(Response {
                request: wire::to_hash(f.required("request")?)?,
                result: Outcome::from_value(f.required("result")?)?,
            }),
            _ => {
                return Object::from_kind(&kind, f)?
                    .map(Payload::Object)
                    .ok_or(Error::Invalid("not a payload"))
            }
        };
        f.finish()?;
        Ok(payload)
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
        }
    }

    fn from_value(value: Value) -> Result<Outcome, Error> {
        let (kind, mut f) = Fields::any(value)?;
        let outcome = match kind.as_str() {
            "not_found" => Outcome::NotFound,
            "failure" => {
                let reason = Reason::parse(wire::to_text(f.required("reason")?)?)?;
                let detail = f.optional("detail").map(wire::to_bytes).transpose()?;
                if detail.as_ref().is_some_and(Vec::is_empty) {
                    return Err(Error::Invalid("an empty `detail`"));
                }
                Outcome::Failure(Failure { reason, detail })
            }
            _ => {
                return Object::from_kind(&kind, f)?
                    .map(Outcome::Object)
                    .ok_or(Error::Invalid("not a result"))
            }
        };
        f.finish()?;
        Ok(outcome)
    }
}

fn namespace(value: Value) -> Result<String, Error> {
    let s = wire::to_text(value)?;
    if !wire::is_namespace(&s) {
        return Err(Error::Invalid("not an extension namespace"));
    }
    Ok(s.to_string())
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
/// be checked before anyone relies on it.
pub fn accept<'a>(request: &Envelope, response: &'a Response) -> Result<&'a Outcome, Mismatch> {
    let Payload::Call(call) = &request.payload else {
        return Err(Mismatch::NotACall);
    };
    if response.request != request.request_hash() {
        return Err(Mismatch::OtherRequest);
    }
    match (call, &response.result) {
        (_, Outcome::Failure(_)) => {}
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
