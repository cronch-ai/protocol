//! JavaScript bindings to `cronch-protocol`. The encoders decode their own output, so they only
//! return bytes the decoders accept.

use cronch_protocol::{Envelope, Error, Hash, Object};
use js_sys::{Array, JsString, Reflect, TypeError, Uint8Array};
use serde::de::DeserializeOwned;
use serde::Serialize;
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

mod extensions;
mod lean4;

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
"#;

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

#[wasm_bindgen(js_name = objectHeader)]
pub fn object_header(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<Vec<u8>> {
    Ok(valid_object(&object)?.header())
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

fn set(target: &JsValue, key: &str, value: &JsValue) {
    let _ = Reflect::set(target, &key.into(), value);
}

fn to_js(value: &impl Serialize) -> JsValue {
    value
        .serialize(&serde_wasm_bindgen::Serializer::new().serialize_maps_as_objects(true))
        .expect("every protocol structure has a JavaScript form")
}

fn from_js<T: DeserializeOwned>(value: &JsValue) -> Result<T> {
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
