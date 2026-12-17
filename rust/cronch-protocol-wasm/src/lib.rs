//! JavaScript bindings to `cronch-protocol`. The encoders decode their own output, so they only
//! return bytes the decoders accept.

use cronch_protocol::{Envelope, Error, Failure, Hash, Object, Outcome};
use js_sys::{Array, JsString, Reflect, TypeError, Uint8Array};
use serde::de::DeserializeOwned;
use serde::Serialize;
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

mod dafny;
mod exchange;
mod execution;
mod extensions;
mod lean4;
mod rocq;
mod verus;

type Result<T> = core::result::Result<T, JsValue>;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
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

/**
 * What composition forms, and the cited goals it leaves open, by their content hashes. With a
 * closed filling, `open` is empty.
 */
export interface Composed {
  formed: string;
  open: Hash[];
}
"#;

/// The protocol release this package is, as `0.16.1`: the version in `rust/Cargo.toml`. A user
/// that pins one release checks it at load.
#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

/// The bytes of an object stored at release `from`, as this release writes them. It runs, in
/// order, every reencode step after `from` that changes objects with no kept source (each
/// `migrations/<a>-<b>.json` with `hand_written`); every other step leaves such bytes as they are.
/// Throws when one of those steps has no conversion in this release, so a user never keeps old
/// bytes under a new release by mistake.
#[wasm_bindgen]
pub fn migrate(from: &str, bytes: &[u8]) -> Result<Vec<u8>> {
    let from = release(from).ok_or_else(|| type_error(&format!("not a release: {from:?}")))?;
    let mut bytes = bytes.to_vec();
    for (to, convert) in CONVERSIONS {
        if from < release(to).expect("a release") {
            let convert = convert.ok_or_else(|| {
                js_sys::Error::new(&format!("no conversion of objects to {to} in this release"))
            })?;
            bytes = convert(&bytes)?;
        }
    }
    Ok(bytes)
}

/// The reencode steps that change objects with no kept source, by the release they lead to, and
/// each one's conversion. Grows with `migrations/`; `js/test/migrate.test.js` checks the two agree.
type Conversion = fn(&[u8]) -> Result<Vec<u8>>;
const CONVERSIONS: &[(&str, Option<Conversion>)] = &[
    // Languages as data: written by the cutover, with its vectors in migrations/0.15.7-0.16.0/.
    ("0.16.0", None),
];

fn release(text: &str) -> Option<(u64, u64, u64)> {
    let mut parts = text.split('.').map(|p| p.parse::<u64>().ok());
    let r = (parts.next()??, parts.next()??, parts.next()??);
    parts.next().is_none().then_some(r)
}

/// The language of the combinators `not`, `all_of` and `any_of` (core.md, Section 7.2).
#[wasm_bindgen(js_name = combinatorsLanguage, unchecked_return_type = "CronchObject")]
pub fn combinators_language() -> JsValue {
    to_js(&Object::Language(
        cronch_protocol::language::combinators_language(),
    ))
}

/// The one language of `effects`.
#[wasm_bindgen(js_name = effectsLanguage, unchecked_return_type = "CronchObject")]
pub fn effects_language() -> JsValue {
    to_js(&Object::Language(
        cronch_protocol::language::effects_language(),
    ))
}

/// The goal that the goal with content hash `goal` does not hold.
#[wasm_bindgen(js_name = notGoal, unchecked_return_type = "CronchObject")]
pub fn not_goal(#[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str) -> Result<JsValue> {
    Ok(to_js(&Object::Goal(cronch_protocol::language::not(
        &hash_arg(goal)?,
    ))))
}

fn hash_arg(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

fn hashes(goals: Vec<String>) -> Result<Vec<Hash>> {
    goals.iter().map(|g| hash_arg(g)).collect()
}

/// The goal that one construction satisfies every one of `goals`. Throws a `TypeError` for fewer
/// than two distinct goals.
#[wasm_bindgen(js_name = allOfGoal, unchecked_return_type = "CronchObject")]
pub fn all_of_goal(
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] goals: Vec<String>,
) -> Result<JsValue> {
    cronch_protocol::language::all_of(&hashes(goals)?)
        .map(|g| to_js(&Object::Goal(g)))
        .ok_or_else(|| TypeError::new("fewer than two distinct goals").into())
}

/// The goal that a construction satisfies any one of `goals`. Throws a `TypeError` for fewer
/// than two distinct goals.
#[wasm_bindgen(js_name = anyOfGoal, unchecked_return_type = "CronchObject")]
pub fn any_of_goal(
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] goals: Vec<String>,
) -> Result<JsValue> {
    cronch_protocol::language::any_of(&hashes(goals)?)
        .map(|g| to_js(&Object::Goal(g)))
        .ok_or_else(|| TypeError::new("fewer than two distinct goals").into())
}

#[wasm_bindgen(js_name = decodeObject, unchecked_return_type = "CronchObject")]
pub fn decode_object(bytes: &[u8]) -> Result<JsValue> {
    Ok(to_js(&Object::decode(bytes).map_err(rejection)?))
}

#[wasm_bindgen(js_name = encodeObject)]
pub fn encode_object(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<Vec<u8>> {
    Ok(valid_object(&object)?.encode())
}

#[wasm_bindgen(js_name = contentHash, unchecked_return_type = "Hash")]
pub fn content_hash(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<String> {
    Ok(valid_object(&object)?.content_hash().to_string())
}

#[wasm_bindgen(js_name = decodeEnvelope, unchecked_return_type = "Envelope")]
pub fn decode_envelope(bytes: &[u8]) -> Result<JsValue> {
    Ok(to_js(&Envelope::decode(bytes).map_err(rejection)?))
}

#[wasm_bindgen(js_name = encodeEnvelope)]
pub fn encode_envelope(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<Vec<u8>> {
    let bytes = from_js::<Envelope>(&envelope)?.encode();
    Envelope::decode(&bytes).map_err(rejection)?;
    Ok(bytes)
}

#[wasm_bindgen(js_name = requestHash, unchecked_return_type = "Hash")]
pub fn request_hash(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<String> {
    Ok(Hash::of(&encode_envelope(envelope)?).to_string())
}

/// `envelope` with `requirement`, a namespace or an extension name, among its requirements, in
/// order. A required namespace must also be in `ext`.
#[wasm_bindgen(js_name = withRequirement, unchecked_return_type = "Envelope")]
pub fn with_requirement(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    requirement: &str,
) -> Result<JsValue> {
    let mut e = from_js::<Envelope>(&envelope)?;
    e.require(requirement);
    Envelope::decode(&e.encode()).map_err(rejection)?;
    Ok(to_js(&e))
}

/// The `unsupported` failure for the requirements of `envelope` that a receiver does not
/// understand: namespaces not in `implemented`, and extension names whose namespace is not in
/// `implemented` or that are not in `understood`. `undefined` if it understands every one.
#[wasm_bindgen(js_name = unsupportedRequirements, unchecked_return_type = "Outcome | undefined")]
pub fn unsupported_requirements(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    implemented: Vec<String>,
    understood: Vec<String>,
) -> Result<JsValue> {
    let e = Envelope::decode(&from_js::<Envelope>(&envelope)?.encode()).map_err(rejection)?;
    let implemented: Vec<&str> = implemented.iter().map(String::as_str).collect();
    let missing = e.unsupported(&implemented, |r| understood.iter().any(|u| u == r));
    Ok(match missing.is_empty() {
        true => JsValue::UNDEFINED,
        false => to_js(&Outcome::Failure(Failure::unsupported(&missing))),
    })
}

/// The requirements an `unsupported` failure lists: empty if it has no detail. `undefined` for a
/// result that is not an `unsupported` failure. Throws a `CronchError` if the detail is not a
/// list of requirements in order, so that the requester discards the response.
#[wasm_bindgen(js_name = notUnderstood, unchecked_return_type = "string[] | undefined")]
pub fn not_understood(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<JsValue> {
    let Outcome::Failure(f) = from_js::<Outcome>(&outcome)? else {
        return Ok(JsValue::UNDEFINED);
    };
    match f.not_understood() {
        None => Ok(JsValue::UNDEFINED),
        Some(r) => Ok(to_js(&r.map_err(rejection)?)),
    }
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

fn valid_object(value: &JsValue) -> Result<Object> {
    Object::decode(&from_js::<Object>(value)?.encode()).map_err(rejection)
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

fn composed(c: cronch_protocol::Composed<String>) -> JsValue {
    let out: JsValue = js_sys::Object::new().into();
    set(&out, "formed", &JsValue::from(c.formed));
    let open: Array = c
        .open
        .iter()
        .map(|h| JsValue::from(h.to_string()))
        .collect();
    set(&out, "open", &open.into());
    out
}

fn set(target: &JsValue, key: &str, value: &JsValue) {
    let _ = Reflect::set(target, &key.into(), value);
}

fn to_js(value: &impl Serialize) -> JsValue {
    value
        .serialize(&serde_wasm_bindgen::Serializer::new().serialize_maps_as_objects(true))
        .expect("every protocol structure has a JavaScript form")
}

pub(crate) fn from_js<T: DeserializeOwned>(value: &JsValue) -> Result<T> {
    if let Some(defect) = invalid_utf16(value, 0) {
        return Err(type_error(&defect));
    }
    serde_wasm_bindgen::from_value(value.clone()).map_err(|e| type_error(&e.to_string()))
}

/// Deeper than any protocol structure.
const MAX_DEPTH: usize = 16;

fn invalid_utf16(value: &JsValue, depth: usize) -> Option<String> {
    if let Some(s) = value.dyn_ref::<JsString>() {
        return (!s.is_valid_utf16()).then(|| format!("{s:?} isn't valid UTF-16"));
    }
    if value.is_instance_of::<Uint8Array>() || !value.is_object() {
        return None;
    }
    if depth == MAX_DEPTH {
        return Some(format!("nested more than {MAX_DEPTH} deep"));
    }
    let children: Array = if Array::is_array(value) {
        value.clone().unchecked_into()
    } else {
        js_sys::Object::values(value.unchecked_ref())
    };
    children
        .iter()
        .find_map(|child| invalid_utf16(&child, depth + 1))
}
