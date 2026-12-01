//! The `revocation/v1` extension: revocations, the Merkle trees of logs, checkpoints, and the
//! extension's calls, results and data.

use super::extensions::valid_envelope;
use super::{from_js, rejection, set, to_js, type_error, Result};
use cronch_protocol::revocation::{
    self, Checkpoint, Digest, Evidence, Grounds, LogCall, LogResult, RevocationData,
};
use cronch_protocol::{Envelope, Hash, Outcome, Payload, PublicKey};
use js_sys::{Array, Uint8Array};
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
export interface RevocationGrounds {
  name: string;
  evidence: Hash[];
}

export interface RevocationEntry {
  revoked: Hash;
  reason: string;
  grounds?: RevocationGrounds;
  issuer: string;
}

export interface CheckpointData {
  origin: string;
  size: bigint;
  root: Uint8Array;
}

export type LogCallData =
  | { kind: "latest"; log: string }
  | { kind: "entries"; log: string; start: bigint; end: bigint }
  | { kind: "inclusion"; log: string; index: bigint; size: bigint }
  | { kind: "consistency"; log: string; first: bigint; second: bigint };

export type LogResultData =
  | { kind: "checkpoint"; checkpoint: string }
  | { kind: "entries"; entries: Uint8Array[] }
  | { kind: "inclusion"; entry: Uint8Array; proof: Uint8Array[] }
  | { kind: "consistency"; proof: Uint8Array[] };

export interface RevocationEvidence {
  log: string;
  index: bigint;
  size: bigint;
  entry: Uint8Array;
  proof: Uint8Array[];
}

export interface RevocationDataValue {
  checkpoints: string[];
  evidence: RevocationEvidence[];
}
"#;

fn field(value: &JsValue, key: &str) -> JsValue {
    js_sys::Reflect::get(value, &key.into()).unwrap_or_default()
}

fn text(value: &JsValue, key: &str) -> Result<String> {
    field(value, key)
        .as_string()
        .ok_or_else(|| type_error(&format!("`{key}` is a string")))
}

fn uint(value: &JsValue, key: &str) -> Result<u64> {
    let v = field(value, key);
    if let Ok(n) = u64::try_from(v.clone()) {
        return Ok(n);
    }
    v.as_f64()
        .filter(|n| n.fract() == 0.0 && *n >= 0.0 && *n <= 9_007_199_254_740_991.0)
        .map(|n| n as u64)
        .ok_or_else(|| type_error(&format!("`{key}` is a non-negative integer")))
}

fn bytes(value: &JsValue, key: &str) -> Result<Vec<u8>> {
    field(value, key)
        .dyn_into::<Uint8Array>()
        .map(|a| a.to_vec())
        .map_err(|_| type_error(&format!("`{key}` is a Uint8Array")))
}

fn byte_list(value: &JsValue) -> Result<Vec<Vec<u8>>> {
    let array = value
        .dyn_ref::<Array>()
        .ok_or_else(|| type_error("expected an array of Uint8Array"))?;
    array
        .iter()
        .map(|item| {
            item.dyn_into::<Uint8Array>()
                .map(|a| a.to_vec())
                .map_err(|_| type_error("expected an array of Uint8Array"))
        })
        .collect()
}

fn size_of(n: u64) -> Result<usize> {
    usize::try_from(n).map_err(|_| type_error("a size past the last entry"))
}

fn digest(bytes: &[u8]) -> Result<Digest> {
    bytes
        .try_into()
        .map_err(|_| type_error("a SHA-256 digest is 32 bytes"))
}

fn digests(value: &JsValue) -> Result<Vec<Digest>> {
    byte_list(value)?.iter().map(|d| digest(d)).collect()
}

fn byte_array(items: &[impl AsRef<[u8]>]) -> JsValue {
    items
        .iter()
        .map(|i| JsValue::from(Uint8Array::from(i.as_ref())))
        .collect::<Array>()
        .into()
}

fn hash(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

fn secret_key(bytes: &[u8]) -> Result<[u8; 32]> {
    bytes
        .try_into()
        .map_err(|_| type_error("an Ed25519 private key is 32 bytes"))
}

fn public_key(text: &str) -> Result<PublicKey> {
    text.parse()
        .map_err(|_| type_error("a public key is `ed25519:` and 64 lowercase hexadecimal digits"))
}

/// A revocation of `revoked`, signed with `secretKey`, as the bytes of its log entry.
#[wasm_bindgen]
pub fn revoke(
    #[wasm_bindgen(js_name = secretKey)] secret: &[u8],
    #[wasm_bindgen(unchecked_param_type = "Hash")] revoked: &str,
    reason: String,
    #[wasm_bindgen(unchecked_param_type = "RevocationGrounds | undefined")] grounds: JsValue,
) -> Result<Vec<u8>> {
    let grounds = if grounds.is_undefined() || grounds.is_null() {
        None
    } else {
        let evidence = field(&grounds, "evidence")
            .dyn_into::<Array>()
            .map_err(|_| type_error("`evidence` is an array of hashes"))?
            .iter()
            .map(|h| {
                h.as_string()
                    .ok_or_else(|| type_error("`evidence` is an array of hashes"))
                    .and_then(|h| hash(&h))
            })
            .collect::<Result<_>>()?;
        Some(Grounds {
            name: text(&grounds, "name")?,
            evidence,
        })
    };
    let r = revocation::revoke(&secret_key(secret)?, hash(revoked)?, reason, grounds);
    let bytes = r.encode();
    revocation::valid(&bytes)
        .ok_or_else(|| rejection(cronch_protocol::Error::Invalid("not a valid revocation")))?;
    Ok(bytes)
}

/// The revocation a log entry is, if it is a valid one: well formed, and signed by its issuer.
#[wasm_bindgen(js_name = revocationOf, unchecked_return_type = "RevocationEntry | undefined")]
pub fn revocation_of(entry: &[u8]) -> JsValue {
    let Some(r) = revocation::valid(entry) else {
        return JsValue::UNDEFINED;
    };
    let out = js_sys::Object::new();
    set(&out, "revoked", &r.revoked.to_string().into());
    set(&out, "reason", &r.reason.into());
    if let Some(g) = r.grounds {
        let grounds = js_sys::Object::new();
        set(&grounds, "name", &g.name.into());
        let evidence: Array = g
            .evidence
            .iter()
            .map(|h| JsValue::from(h.to_string()))
            .collect();
        set(&grounds, "evidence", &evidence.into());
        set(&out, "grounds", &grounds.into());
    }
    set(&out, "issuer", &r.issuer.to_string().into());
    out.into()
}

/// The root hash of a log whose entries are `entries`.
#[wasm_bindgen(js_name = merkleRoot)]
pub fn merkle_root(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: JsValue,
) -> Result<Vec<u8>> {
    Ok(revocation::root(&byte_list(&entries)?).to_vec())
}

/// The inclusion proof of the entry at `index` among `entries`.
#[wasm_bindgen(js_name = inclusionProof, unchecked_return_type = "Uint8Array[]")]
pub fn inclusion_proof(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: JsValue,
    index: u64,
) -> Result<JsValue> {
    let proof = revocation::inclusion_proof(&byte_list(&entries)?, size_of(index)?)
        .ok_or_else(|| type_error("an index past the last entry"))?;
    Ok(byte_array(&proof))
}

/// The consistency proof between the log of the first `first` of `entries` and all of them.
#[wasm_bindgen(js_name = consistencyProof, unchecked_return_type = "Uint8Array[]")]
pub fn consistency_proof(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: JsValue,
    first: u64,
) -> Result<JsValue> {
    let proof = revocation::consistency_proof(&byte_list(&entries)?, size_of(first)?)
        .ok_or_else(|| type_error("a first size past the last entry"))?;
    Ok(byte_array(&proof))
}

/// Whether `proof` shows that `entry` is at `index` in the log of `size` whose root hash is `root`.
#[wasm_bindgen(js_name = verifyInclusion)]
pub fn verify_inclusion(
    entry: &[u8],
    index: u64,
    size: u64,
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] proof: JsValue,
    root: &[u8],
) -> Result<bool> {
    Ok(revocation::verify_inclusion(
        entry,
        index,
        size,
        &digests(&proof)?,
        &digest(root)?,
    ))
}

/// Whether `proof` shows that the log of size `first` is a prefix of the log of size `second`.
#[wasm_bindgen(js_name = verifyConsistency)]
pub fn verify_consistency(
    first: u64,
    second: u64,
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] proof: JsValue,
    #[wasm_bindgen(js_name = firstRoot)] first_root: &[u8],
    #[wasm_bindgen(js_name = secondRoot)] second_root: &[u8],
) -> Result<bool> {
    Ok(revocation::verify_consistency(
        first,
        second,
        &digests(&proof)?,
        &digest(first_root)?,
        &digest(second_root)?,
    ))
}

fn checkpoint_js(c: Checkpoint) -> JsValue {
    let out = js_sys::Object::new();
    set(&out, "origin", &c.origin.into());
    set(&out, "size", &c.size.into());
    set(&out, "root", &Uint8Array::from(&c.root[..]).into());
    out.into()
}

/// The checkpoint of the log `origin` of `size` entries with root hash `root`, as a signed note
/// with one signature by `secretKey`.
#[wasm_bindgen(js_name = signCheckpoint)]
pub fn sign_checkpoint(
    origin: String,
    size: u64,
    root: &[u8],
    #[wasm_bindgen(js_name = secretKey)] secret: &[u8],
) -> Result<String> {
    if origin.is_empty() || origin.contains(['\n', ' ', '+']) {
        return Err(type_error(
            "an origin is non-empty, with no space, newline or `+`",
        ));
    }
    let text = Checkpoint {
        origin: origin.clone(),
        size,
        root: digest(root)?,
    }
    .text();
    Ok(revocation::sign_checkpoint(
        &text,
        &origin,
        &secret_key(secret)?,
    ))
}

/// The checkpoint `note` carries, if it is a valid checkpoint of the log with `origin` and `key`.
#[wasm_bindgen(js_name = verifyCheckpoint, unchecked_return_type = "CheckpointData | undefined")]
pub fn verify_checkpoint(note: &str, origin: &str, key: &str) -> Result<JsValue> {
    Ok(
        revocation::verify_checkpoint(note, origin, &public_key(key)?)
            .map_or(JsValue::UNDEFINED, checkpoint_js),
    )
}

/// The checkpoint `note` carries, if it is well formed, without checking any signature.
#[wasm_bindgen(js_name = checkpointOf, unchecked_return_type = "CheckpointData | undefined")]
pub fn checkpoint_of(note: &str) -> JsValue {
    Checkpoint::of_note(note).map_or(JsValue::UNDEFINED, checkpoint_js)
}

/// A call to a log.
#[wasm_bindgen(js_name = logCall, unchecked_return_type = "Call")]
pub fn log_call(
    #[wasm_bindgen(unchecked_param_type = "LogCallData")] call: JsValue,
) -> Result<JsValue> {
    let log = text(&call, "log")?;
    let call = match text(&call, "kind")?.as_str() {
        "latest" => LogCall::Latest { log },
        "entries" => LogCall::Entries {
            log,
            start: uint(&call, "start")?,
            end: uint(&call, "end")?,
        },
        "inclusion" => LogCall::Inclusion {
            log,
            index: uint(&call, "index")?,
            size: uint(&call, "size")?,
        },
        "consistency" => LogCall::Consistency {
            log,
            first: uint(&call, "first")?,
            second: uint(&call, "second")?,
        },
        _ => return Err(type_error("not a kind of log call")),
    };
    let call = call.to_call();
    LogCall::of(&call).map_err(rejection)?;
    Ok(to_js(&call))
}

/// The `revocation/v1` call `envelope` carries, if any.
#[wasm_bindgen(js_name = logCallOf, unchecked_return_type = "LogCallData | undefined")]
pub fn log_call_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let e = valid_envelope(&envelope)?;
    let Payload::Call(call) = &e.payload else {
        return Ok(JsValue::UNDEFINED);
    };
    let Some(call) = LogCall::of(call).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let out = js_sys::Object::new();
    set(&out, "log", &call.log().into());
    let (kind, a, b) = match call {
        LogCall::Latest { .. } => ("latest", None, None),
        LogCall::Entries { start, end, .. } => {
            ("entries", Some(("start", start)), Some(("end", end)))
        }
        LogCall::Inclusion { index, size, .. } => {
            ("inclusion", Some(("index", index)), Some(("size", size)))
        }
        LogCall::Consistency { first, second, .. } => (
            "consistency",
            Some(("first", first)),
            Some(("second", second)),
        ),
    };
    set(&out, "kind", &kind.into());
    for (key, n) in [a, b].into_iter().flatten() {
        set(&out, key, &n.into());
    }
    Ok(out.into())
}

/// The result that answers a call to a log.
#[wasm_bindgen(js_name = logResult, unchecked_return_type = "Outcome")]
pub fn log_result(
    #[wasm_bindgen(unchecked_param_type = "LogResultData")] result: JsValue,
) -> Result<JsValue> {
    let result = match text(&result, "kind")?.as_str() {
        "checkpoint" => LogResult::Checkpoint(text(&result, "checkpoint")?),
        "entries" => LogResult::Entries(byte_list(&field(&result, "entries"))?),
        "inclusion" => LogResult::Inclusion {
            entry: bytes(&result, "entry")?,
            proof: digests(&field(&result, "proof"))?,
        },
        "consistency" => LogResult::Consistency(digests(&field(&result, "proof"))?),
        _ => return Err(type_error("not a kind of log result")),
    };
    Ok(to_js(&result.to_outcome()))
}

/// The `revocation/v1` result `outcome` is, if any.
#[wasm_bindgen(js_name = logResultOf, unchecked_return_type = "LogResultData | undefined")]
pub fn log_result_of(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<JsValue> {
    let outcome = from_js::<Outcome>(&outcome)?;
    let Some(result) = LogResult::of(&outcome).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let out = js_sys::Object::new();
    match result {
        LogResult::Checkpoint(note) => {
            set(&out, "kind", &"checkpoint".into());
            set(&out, "checkpoint", &note.into());
        }
        LogResult::Entries(entries) => {
            set(&out, "kind", &"entries".into());
            set(&out, "entries", &byte_array(&entries));
        }
        LogResult::Inclusion { entry, proof } => {
            set(&out, "kind", &"inclusion".into());
            set(&out, "entry", &Uint8Array::from(&entry[..]).into());
            set(&out, "proof", &byte_array(&proof));
        }
        LogResult::Consistency(proof) => {
            set(&out, "kind", &"consistency".into());
            set(&out, "proof", &byte_array(&proof));
        }
    }
    Ok(out.into())
}

/// The `revocation/v1` data `envelope` carries, if any, with its evidence verified against its
/// checkpoints.
#[wasm_bindgen(js_name = revocationDataOf, unchecked_return_type = "RevocationDataValue | undefined")]
pub fn revocation_data_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let e = valid_envelope(&envelope)?;
    let Some(data) = e.data(revocation::NAMESPACE) else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = RevocationData::decode(data).map_err(rejection)?;
    data.verify().map_err(rejection)?;
    let out = js_sys::Object::new();
    let checkpoints: Array = data
        .checkpoints
        .iter()
        .map(|c| JsValue::from(c.as_str()))
        .collect();
    set(&out, "checkpoints", &checkpoints.into());
    let evidence: Array = data
        .evidence
        .into_iter()
        .map(|e| {
            let item = js_sys::Object::new();
            set(&item, "log", &e.log.into());
            set(&item, "index", &e.index.into());
            set(&item, "size", &e.size.into());
            set(&item, "entry", &Uint8Array::from(&e.entry[..]).into());
            set(&item, "proof", &byte_array(&e.proof));
            JsValue::from(item)
        })
        .collect();
    set(&out, "evidence", &evidence.into());
    Ok(out.into())
}

/// `envelope` with `data` as its `revocation/v1` data.
#[wasm_bindgen(js_name = withRevocationData, unchecked_return_type = "Envelope")]
pub fn with_revocation_data(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    #[wasm_bindgen(unchecked_param_type = "RevocationDataValue")] data: JsValue,
) -> Result<JsValue> {
    let mut e: Envelope = valid_envelope(&envelope)?;
    let list = |key: &str| -> Result<Array> {
        let v = field(&data, key);
        if v.is_undefined() {
            return Ok(Array::new());
        }
        v.dyn_into::<Array>()
            .map_err(|_| type_error(&format!("`{key}` is an array")))
    };
    let checkpoints = list("checkpoints")?
        .iter()
        .map(|c| {
            c.as_string()
                .ok_or_else(|| type_error("a checkpoint is a string"))
        })
        .collect::<Result<_>>()?;
    let evidence = list("evidence")?
        .iter()
        .map(|item| {
            Ok(Evidence {
                log: text(&item, "log")?,
                index: uint(&item, "index")?,
                size: uint(&item, "size")?,
                entry: bytes(&item, "entry")?,
                proof: digests(&field(&item, "proof"))?,
            })
        })
        .collect::<Result<_>>()?;
    let data = RevocationData {
        checkpoints,
        evidence,
    };
    data.verify().map_err(rejection)?;
    e.replace_data(revocation::NAMESPACE.to_string(), data.encode());
    revocation::check(&e).map_err(rejection)?;
    Envelope::decode(&e.encode()).map_err(rejection)?;
    Ok(to_js(&e))
}
