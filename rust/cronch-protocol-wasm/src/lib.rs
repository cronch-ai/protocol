//! JavaScript bindings to `cronch-protocol`. The encoders decode their own output, so they only
//! return bytes the decoders accept.

use cronch_protocol::{
    Call, Construction, Definition, Envelope, Error, Failure, Goal, Hash, Holes, Object, Outcome,
    Payload, Reason, Response,
};
use js_sys::{Array, JsString, Map, Reflect, TypeError, Uint8Array};
use std::collections::{BTreeMap, BTreeSet};
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

type Result<T> = core::result::Result<T, JsValue>;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** `sha256:` and 64 lowercase hex digits. */
export type Hash = string;

/** Sorted when decoded; sorted and deduplicated when encoded. */
export type HashSet = Hash[];

export interface Goal {
  type: "goal";
  spec_lang: string;
  spec: Uint8Array;
  context: HashSet;
}

export interface Construction {
  type: "construction";
  goal: Hash;
  term: Uint8Array;
  /** Sorted by content hash when decoded; sorted and deduplicated when encoded. */
  holes: Goal[];
  deps: HashSet;
}

export interface Definition {
  type: "definition";
  spec_lang: string;
  body: Uint8Array;
  context: HashSet;
}

export type CronchObject = Goal | Construction | Definition;

export interface Solve {
  type: "solve";
  goal: Goal;
}

export interface Fetch {
  type: "fetch";
  hash: Hash;
}

export interface NotFound {
  type: "not_found";
}

export interface Failure {
  type: "failure";
  /** `unsolved`, `unsupported`, `refused`, or an extension's reason such as `deadline/v1:expired`. */
  reason: string;
  /** Absent, or non-empty bytes. */
  detail?: Uint8Array;
}

export type Outcome = CronchObject | NotFound | Failure;

export interface Response {
  type: "response";
  request: Hash;
  result: Outcome;
}

export type Payload = CronchObject | Solve | Fetch | Response;

export interface Envelope {
  type: "envelope";
  version: 1;
  nonce: Uint8Array;
  payload: Payload;
  ext: Record<string, Uint8Array>;
  /** Sorted when decoded; sorted and deduplicated when encoded. */
  critical: string[];
}

/**
 * Thrown for bytes or a structure the protocol does not allow. A structure of the wrong shape is
 * a `TypeError` instead.
 */
export interface CronchError extends Error {
  name: "CronchError";
  /** `unsupported_version` if the only defect is the protocol version, `invalid` otherwise. */
  kind: "invalid" | "unsupported_version";
  version?: bigint;
}
"#;

#[wasm_bindgen(js_name = decodeObject, unchecked_return_type = "CronchObject")]
pub fn decode_object(bytes: &[u8]) -> Result<JsValue> {
    Ok(object_to_js(&Object::decode(bytes).map_err(rejection)?))
}

#[wasm_bindgen(js_name = encodeObject)]
pub fn encode_object(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<Vec<u8>> {
    let object = object_from_js(&object)?;
    let bytes = object.encode();
    Object::decode(&bytes).map_err(rejection)?;
    Ok(bytes)
}

#[wasm_bindgen(js_name = objectHeader)]
pub fn object_header(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<Vec<u8>> {
    Ok(object_from_js(&object)?.header())
}

#[wasm_bindgen(js_name = contentHash, unchecked_return_type = "Hash")]
pub fn content_hash(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<String> {
    Ok(object_from_js(&object)?.content_hash().to_string())
}

#[wasm_bindgen(js_name = decodeEnvelope, unchecked_return_type = "Envelope")]
pub fn decode_envelope(bytes: &[u8]) -> Result<JsValue> {
    Ok(envelope_to_js(&Envelope::decode(bytes).map_err(rejection)?))
}

#[wasm_bindgen(js_name = encodeEnvelope)]
pub fn encode_envelope(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<Vec<u8>> {
    let envelope = envelope_from_js(&envelope)?;
    let bytes = envelope.encode();
    Envelope::decode(&bytes).map_err(rejection)?;
    Ok(bytes)
}

#[wasm_bindgen(js_name = requestHash, unchecked_return_type = "Hash")]
pub fn request_hash(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<String> {
    Ok(Hash::of(&encode_envelope(envelope)?).to_string())
}

#[wasm_bindgen(js_name = hashOf, unchecked_return_type = "Hash")]
pub fn hash_of(bytes: &[u8]) -> String {
    Hash::of(bytes).to_string()
}

#[wasm_bindgen(js_name = parseHash)]
pub fn parse_hash(#[wasm_bindgen(unchecked_param_type = "Hash")] text: &str) -> Result<Vec<u8>> {
    let hash: Hash = text.parse().map_err(|e| type_error(&format!("{e}")))?;
    Ok(hash.digest().to_vec())
}

#[wasm_bindgen(js_name = formatHash, unchecked_return_type = "Hash")]
pub fn format_hash(digest: &[u8]) -> Result<String> {
    let digest: [u8; 32] = digest
        .try_into()
        .map_err(|_| type_error("a SHA-256 digest is 32 bytes"))?;
    Ok(Hash::from_digest(digest).to_string())
}

fn rejection(e: Error) -> JsValue {
    let error = js_sys::Error::new(&e.to_string());
    error.set_name("CronchError");
    let kind = match e {
        Error::UnsupportedVersion(_) => "unsupported_version",
        _ => "invalid",
    };
    set(&error, "kind", &kind.into());
    if let Error::UnsupportedVersion(v) = e {
        set(&error, "version", &v.into());
    }
    error.into()
}

fn type_error(message: &str) -> JsValue {
    TypeError::new(message).into()
}

fn set(target: &JsValue, key: &str, value: &JsValue) {
    let _ = Reflect::set(target, &key.into(), value);
}

fn record(entries: &[(&str, JsValue)]) -> JsValue {
    let object = js_sys::Object::new();
    for (key, value) in entries {
        set(&object, key, value);
    }
    object.into()
}

fn bytes_to_js(bytes: &[u8]) -> JsValue {
    Uint8Array::from(bytes).into()
}

fn hash_to_js(hash: &Hash) -> JsValue {
    hash.to_string().into()
}

fn hashes_to_js<'a>(hashes: impl IntoIterator<Item = &'a Hash>) -> JsValue {
    hashes.into_iter().map(hash_to_js).collect::<Array>().into()
}

fn goal_to_js(g: &Goal) -> JsValue {
    record(&[
        ("type", "goal".into()),
        ("spec_lang", g.spec_lang.as_str().into()),
        ("spec", bytes_to_js(&g.spec)),
        ("context", hashes_to_js(&g.context)),
    ])
}

fn object_to_js(object: &Object) -> JsValue {
    match object {
        Object::Goal(g) => goal_to_js(g),
        Object::Construction(c) => record(&[
            ("type", "construction".into()),
            ("goal", hash_to_js(&c.goal)),
            ("term", bytes_to_js(&c.term)),
            (
                "holes",
                c.holes
                    .iter()
                    .map(|(_, g)| goal_to_js(g))
                    .collect::<Array>()
                    .into(),
            ),
            ("deps", hashes_to_js(&c.deps)),
        ]),
        Object::Definition(d) => record(&[
            ("type", "definition".into()),
            ("spec_lang", d.spec_lang.as_str().into()),
            ("body", bytes_to_js(&d.body)),
            ("context", hashes_to_js(&d.context)),
        ]),
    }
}

fn envelope_to_js(e: &Envelope) -> JsValue {
    let ext = js_sys::Object::new();
    for (ns, data) in &e.ext {
        set(&ext, ns, &bytes_to_js(data));
    }
    let mut critical: Vec<&String> = e.critical.iter().collect();
    critical.sort_by(|a, b| key_order(a.as_bytes(), b.as_bytes()));
    record(&[
        ("type", "envelope".into()),
        ("version", 1.into()),
        ("nonce", bytes_to_js(&e.nonce)),
        ("payload", payload_to_js(&e.payload)),
        ("ext", ext.into()),
        (
            "critical",
            critical
                .into_iter()
                .map(|ns| JsValue::from(ns.as_str()))
                .collect::<Array>()
                .into(),
        ),
    ])
}

fn payload_to_js(p: &Payload) -> JsValue {
    match p {
        Payload::Object(o) => object_to_js(o),
        Payload::Call(Call::Solve(g)) => {
            record(&[("type", "solve".into()), ("goal", goal_to_js(g))])
        }
        Payload::Call(Call::Fetch(h)) => {
            record(&[("type", "fetch".into()), ("hash", hash_to_js(h))])
        }
        Payload::Response(r) => record(&[
            ("type", "response".into()),
            ("request", hash_to_js(&r.request)),
            ("result", outcome_to_js(&r.result)),
        ]),
    }
}

fn outcome_to_js(o: &Outcome) -> JsValue {
    match o {
        Outcome::Object(o) => object_to_js(o),
        Outcome::NotFound => record(&[("type", "not_found".into())]),
        Outcome::Failure(f) => {
            let failure = record(&[
                ("type", "failure".into()),
                ("reason", f.reason.as_str().into()),
            ]);
            if let Some(detail) = &f.detail {
                set(&failure, "detail", &bytes_to_js(detail));
            }
            failure
        }
    }
}

fn key_order(a: &[u8], b: &[u8]) -> core::cmp::Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

fn field(object: &JsValue, key: &str) -> Result<JsValue> {
    if !object.is_object() {
        return Err(type_error(&format!(
            "expected an object with a `{key}` field"
        )));
    }
    Reflect::get(object, &key.into())
}

fn kind(object: &JsValue) -> Result<String> {
    text(&field(object, "type")?, "type")
}

fn text(value: &JsValue, what: &str) -> Result<String> {
    match value.dyn_ref::<JsString>() {
        Some(s) if s.is_valid_utf16() => Ok(String::from(s)),
        Some(_) => Err(type_error(&format!("`{what}` isn't valid UTF-16"))),
        None => Err(type_error(&format!("`{what}` must be a string"))),
    }
}

fn bytes(value: &JsValue, what: &str) -> Result<Vec<u8>> {
    match value.dyn_ref::<Uint8Array>() {
        Some(b) => Ok(b.to_vec()),
        None => Err(type_error(&format!("`{what}` must be a Uint8Array"))),
    }
}

fn array(value: &JsValue, what: &str) -> Result<Vec<JsValue>> {
    if !Array::is_array(value) {
        return Err(type_error(&format!("`{what}` must be an array")));
    }
    Ok(value.unchecked_ref::<Array>().iter().collect())
}

fn hash(value: &JsValue, what: &str) -> Result<Hash> {
    text(value, what)?.parse().map_err(|_| {
        type_error(&format!(
            "`{what}` must be a hash's text form: `sha256:` and 64 lowercase hex digits"
        ))
    })
}

fn hash_set(value: &JsValue, what: &str) -> Result<BTreeSet<Hash>> {
    array(value, what)?.iter().map(|h| hash(h, what)).collect()
}

fn goal_from_js(value: &JsValue) -> Result<Goal> {
    match kind(value)?.as_str() {
        "goal" => goal_fields(value),
        _ => Err(type_error("expected a goal")),
    }
}

fn goal_fields(value: &JsValue) -> Result<Goal> {
    Ok(Goal {
        spec_lang: text(&field(value, "spec_lang")?, "spec_lang")?,
        spec: bytes(&field(value, "spec")?, "spec")?,
        context: hash_set(&field(value, "context")?, "context")?,
    })
}

fn object_of_kind(kind: &str, value: &JsValue) -> Result<Option<Object>> {
    Ok(Some(match kind {
        "goal" => Object::Goal(goal_fields(value)?),
        "construction" => Object::Construction(Construction {
            goal: hash(&field(value, "goal")?, "goal")?,
            term: bytes(&field(value, "term")?, "term")?,
            holes: array(&field(value, "holes")?, "holes")?
                .iter()
                .map(goal_from_js)
                .collect::<Result<Holes>>()?,
            deps: hash_set(&field(value, "deps")?, "deps")?,
        }),
        "definition" => Object::Definition(Definition {
            spec_lang: text(&field(value, "spec_lang")?, "spec_lang")?,
            body: bytes(&field(value, "body")?, "body")?,
            context: hash_set(&field(value, "context")?, "context")?,
        }),
        _ => return Ok(None),
    }))
}

fn object_from_js(value: &JsValue) -> Result<Object> {
    object_of_kind(&kind(value)?, value)?.ok_or_else(|| type_error("expected an object"))
}

fn envelope_from_js(value: &JsValue) -> Result<Envelope> {
    if kind(value)? != "envelope" {
        return Err(type_error("expected an envelope"));
    }
    if field(value, "version")? != 1 {
        return Err(type_error("`version` must be 1"));
    }
    let ext_value = field(value, "ext")?;
    if !ext_value.is_object() || Array::is_array(&ext_value) || ext_value.is_instance_of::<Map>() {
        return Err(type_error("`ext` must be an object"));
    }
    let mut ext = BTreeMap::new();
    for entry in js_sys::Object::entries(ext_value.unchecked_ref()).iter() {
        let entry: Array = entry.unchecked_into();
        ext.insert(text(&entry.get(0), "ext")?, bytes(&entry.get(1), "ext")?);
    }
    Ok(Envelope {
        nonce: bytes(&field(value, "nonce")?, "nonce")?,
        payload: payload_from_js(&field(value, "payload")?)?,
        ext,
        critical: array(&field(value, "critical")?, "critical")?
            .iter()
            .map(|ns| text(ns, "critical"))
            .collect::<Result<_>>()?,
    })
}

fn payload_from_js(value: &JsValue) -> Result<Payload> {
    let kind = kind(value)?;
    Ok(match kind.as_str() {
        "solve" => Payload::Call(Call::Solve(goal_from_js(&field(value, "goal")?)?)),
        "fetch" => Payload::Call(Call::Fetch(hash(&field(value, "hash")?, "hash")?)),
        "response" => Payload::Response(Response {
            request: hash(&field(value, "request")?, "request")?,
            result: outcome_from_js(&field(value, "result")?)?,
        }),
        _ => Payload::Object(
            object_of_kind(&kind, value)?.ok_or_else(|| type_error("expected a payload"))?,
        ),
    })
}

fn outcome_from_js(value: &JsValue) -> Result<Outcome> {
    let kind = kind(value)?;
    Ok(match kind.as_str() {
        "not_found" => Outcome::NotFound,
        "failure" => {
            let reason = match text(&field(value, "reason")?, "reason")?.as_str() {
                "unsolved" => Reason::Unsolved,
                "unsupported" => Reason::Unsupported,
                "refused" => Reason::Refused,
                other => Reason::Extension(other.into()),
            };
            let detail = field(value, "detail")?;
            let detail = if detail.is_undefined() {
                None
            } else {
                Some(bytes(&detail, "detail")?)
            };
            Outcome::Failure(Failure { reason, detail })
        }
        _ => Outcome::Object(
            object_of_kind(&kind, value)?.ok_or_else(|| type_error("expected a result"))?,
        ),
    })
}
