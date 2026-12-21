//! Any value of the protocol's encoding profile (spec/core.md, Section 2), read and written, and
//! `signed/v1` verification of any signed bytes. A node needs these for structures this package
//! has no type for, such as an extension's, so that it writes no CBOR or signature code itself.

use super::{rejection, type_error, Result};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::signed::{self, Signatures, ED25519, ML_DSA_65};
use cronch_protocol::{Error, Hash};
use js_sys::{Array, BigInt, JsString, Reflect, Uint8Array};
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** A link (tag 42 around a CID) to the object with content hash `hash`. Made by `link`. */
export interface CborLink {
  readonly hash: Hash;
}

/**
 * A value of the protocol's encoding profile: an unsigned integer (a `bigint` when decoded; a
 * non-negative safe integer `number` is also accepted when encoding), a byte string, a text
 * string, an array, a map with text keys (a plain object), or a link.
 */
export type CborValue =
  | bigint
  | number
  | Uint8Array
  | string
  | CborValue[]
  | { [key: string]: CborValue }
  | CborLink;

/** Signatures of some signed bytes, one under each algorithm of a key, by its JOSE name. */
export interface SignaturesData {
  "Ed25519"?: Uint8Array;
  "ML-DSA-65"?: Uint8Array;
}
"#;

#[wasm_bindgen(inline_js = "
class CborLink {
  constructor(hash) {
    this.hash = hash;
    Object.freeze(this);
  }
}
export function new_link(hash) { return new CborLink(hash); }
export function link_hash(value) { return value instanceof CborLink ? value.hash : undefined; }
")]
extern "C" {
    fn new_link(hash: &str) -> JsValue;
    fn link_hash(value: &JsValue) -> Option<String>;
}

/// The link to the object with content hash `hash`, for `encodeCbor`.
#[wasm_bindgen(js_name = link, unchecked_return_type = "CborLink")]
pub fn link(#[wasm_bindgen(unchecked_param_type = "Hash")] hash: &str) -> Result<JsValue> {
    let h: Hash = hash.parse().map_err(|e| type_error(&format!("{e}")))?;
    Ok(new_link(&h.to_string()))
}

/// The value that `bytes` encode. Throws a `CronchError` unless `bytes` are exactly one value in
/// the protocol's encoding profile, in its one canonical encoding.
#[wasm_bindgen(js_name = decodeCbor, unchecked_return_type = "CborValue")]
pub fn decode_cbor(bytes: &[u8]) -> Result<JsValue> {
    let value = cbor::decode(bytes)
        .ok_or_else(|| rejection(Error::Invalid("not one value in the encoding profile")))?;
    Ok(to_js(&value))
}

/// The one canonical encoding of `value` in the protocol's encoding profile: each map's keys in
/// the order of their encodings, every argument in its shortest form. Throws a `TypeError` for
/// anything outside the profile, such as a negative or fractional number or nesting deeper than
/// 16 levels.
#[wasm_bindgen(js_name = encodeCbor)]
pub fn encode_cbor(
    #[wasm_bindgen(unchecked_param_type = "CborValue")] value: JsValue,
) -> Result<Vec<u8>> {
    let bytes = cbor::encode(&from_js(&value, 0)?);
    // `cbor::encode` gives the canonical encoding of any well-formed value; decoding it checks
    // that this one is, depth included.
    cbor::decode(&bytes)
        .ok_or_else(|| type_error("nested deeper than the encoding profile allows"))?;
    Ok(bytes)
}

/// Whether `signatures` are a valid `signed/v1` signature of `message` under `key`: one by each of
/// its public keys, each verifying (spec/signed-v1.md, Section 5). `message` is the signed bytes,
/// domain-separation prefix included, as the structure's own specification defines them.
#[wasm_bindgen(js_name = verifyBytes)]
pub fn verify_bytes(
    key: &str,
    message: &[u8],
    #[wasm_bindgen(unchecked_param_type = "SignaturesData")] signatures: JsValue,
) -> Result<bool> {
    let key: signed::Key = key
        .parse()
        .map_err(|_| type_error("a key is its encoding as lowercase hexadecimal digits"))?;
    let part = |name: &str| -> Result<Option<Vec<u8>>> {
        let value = Reflect::get(&signatures, &name.into()).unwrap_or_default();
        if value.is_undefined() {
            return Ok(None);
        }
        value
            .dyn_into::<Uint8Array>()
            .map(|b| Some(b.to_vec()))
            .map_err(|_| type_error("a signature is a Uint8Array"))
    };
    let ed25519 = match part(ED25519)? {
        Some(b) => Some(
            b.try_into()
                .map_err(|_| type_error("an Ed25519 signature is 64 bytes"))?,
        ),
        None => None,
    };
    let ml_dsa_65 = match part(ML_DSA_65)? {
        Some(b) => Some(
            b.try_into()
                .map_err(|_| type_error("an ML-DSA-65 signature is 3309 bytes"))?,
        ),
        None => None,
    };
    let Some(signatures) = Signatures::new(ed25519, ml_dsa_65) else {
        return Ok(false);
    };
    Ok(signed::verify_bytes(&key, message, &signatures))
}

pub(crate) fn to_js(value: &Value) -> JsValue {
    match value {
        Value::Uint(n) => BigInt::from(*n).into(),
        Value::Bytes(b) => Uint8Array::from(&b[..]).into(),
        Value::Text(t) => text(t).into(),
        Value::Array(xs) => xs.iter().map(to_js).collect::<Array>().into(),
        Value::Map(entries) => {
            let pairs: Array = entries
                .iter()
                .map(|(k, v)| Array::of2(&text(k).into(), &to_js(v)))
                .collect();
            // `fromEntries` defines each key as its own property, `__proto__` included.
            js_sys::Object::from_entries(&pairs)
                .expect("an array of pairs has entries")
                .into()
        }
        Value::Link(b) => {
            let hash = Hash::from_link(b).expect("a decoded link names a hash");
            new_link(&hash.to_string())
        }
    }
}

fn text(utf8: &[u8]) -> String {
    String::from_utf8(utf8.to_vec()).expect("decoded text is UTF-8")
}

/// Deeper than this, the result can't decode, so `encode_cbor` refuses it; stopping here bounds
/// the recursion on a cyclic value.
const MAX_DEPTH: usize = cbor::MAX_DEPTH + 1;

pub(crate) fn from_js(value: &JsValue, depth: usize) -> Result<Value> {
    if depth > MAX_DEPTH {
        return Err(type_error("nested deeper than the encoding profile allows"));
    }
    if let Some(n) = value.dyn_ref::<BigInt>() {
        return u64::try_from(n.clone())
            .map(Value::Uint)
            .map_err(|_| type_error("an integer is between 0 and 2^64 - 1"));
    }
    if let Some(n) = value.as_f64() {
        if n >= 0.0 && n.fract() == 0.0 && n <= 9_007_199_254_740_991.0 {
            return Ok(Value::Uint(n as u64));
        }
        return Err(type_error("a number is a non-negative safe integer"));
    }
    if let Some(s) = value.dyn_ref::<JsString>() {
        return utf8(s).map(Value::Text);
    }
    if let Some(b) = value.dyn_ref::<Uint8Array>() {
        return Ok(Value::Bytes(b.to_vec()));
    }
    if let Some(hash) = link_hash(value) {
        let h: Hash = hash.parse().map_err(|e| type_error(&format!("{e}")))?;
        return Ok(h.to_link());
    }
    if Array::is_array(value) {
        let items: Array = value.clone().unchecked_into();
        return items
            .iter()
            .map(|x| from_js(&x, depth + 1))
            .collect::<Result<Vec<_>>>()
            .map(Value::Array);
    }
    if value.is_object() && !value.is_function() {
        let mut entries = Vec::new();
        for pair in js_sys::Object::entries(value.unchecked_ref()).iter() {
            let pair: Array = pair.unchecked_into();
            let key = utf8(pair.get(0).unchecked_ref())?;
            entries.push((key, from_js(&pair.get(1), depth + 1)?));
        }
        // Text keys sort by their encodings: shorter first, then bytewise.
        entries.sort_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
        return Ok(Value::Map(entries));
    }
    Err(type_error(
        "not a value of the encoding profile: undefined, null, a boolean or a function",
    ))
}

fn utf8(s: &JsString) -> Result<Vec<u8>> {
    if !s.is_valid_utf16() {
        return Err(type_error(&format!("{s:?} isn't valid UTF-16")));
    }
    Ok(String::from(s).into_bytes())
}
