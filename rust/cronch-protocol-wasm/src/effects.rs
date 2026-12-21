//! The `effects/v1` extension: signed run envelopes, signed outcomes, and transcript heads.

use super::execution::{
    bytes_field, hash, public_key, receipt, secret_key, signatures_js, string_field,
};
use super::{cbor, from_js, rejection, set, to_js, type_error, Result};
use cronch_protocol::effects::{
    self, Discard, End, Entry, Grant, Outcome, Permission, Run, TreeHead,
};
use cronch_protocol::{Envelope, Error, Failure, Payload};
use js_sys::{Array, Reflect, Uint8Array};
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** What a grant lets a run request of one effect signature, and the executor that performs it. */
export interface EffectsPermissionData {
  signature: Hash;
  operations: string[];
  executor: string;
  capability?: Uint8Array;
}

/** An effects/v1 run: a program, its input, and a grant whose permissions are in ascending order of `signature`. */
export interface EffectsRunData {
  program: Hash;
  input: CborValue;
  grant: EffectsPermissionData[];
}

/** How a run ended: the program halted with a result, or the runner stopped it. */
export type EffectsEnd = { result: CborValue } | { stopped: Failure };

/** The head of a transcript: its number of entries, and its RFC 9162 Merkle tree hash. */
export interface TreeHeadData {
  size: bigint;
  root: Uint8Array;
}

/** What a runner signs in an outcome. */
export interface EffectsOutcomeFields {
  request: Hash;
  program: Hash;
  end: EffectsEnd;
  transcript: TreeHeadData;
  spent: Record<string, bigint>;
}

/** The fields of a parsed, signed effects/v1 outcome. */
export interface EffectsOutcomeData extends EffectsOutcomeFields {
  runner: string;
  signature: SignaturesData;
}

/** An entry of a run's transcript. An answered entry's receipt is an execution/v1 receipt outcome. */
export type EffectsEntryData =
  | { type: "effects/v1:started"; run: Hash; program: Hash; input: CborValue }
  | { type: "effects/v1:requested"; signature: Hash; operation: string; args: CborValue }
  | { type: "effects/v1:answered"; response: CborValue; receipt?: Outcome }
  | { type: "effects/v1:halted"; result: CborValue }
  | { type: "effects/v1:stopped"; reason: Failure };
"#;

fn field(value: &JsValue, name: &str) -> JsValue {
    Reflect::get(value, &name.into()).unwrap_or_default()
}

fn cbor_field(value: &JsValue, name: &str) -> Result<cronch_protocol::cbor::Value> {
    cbor::from_js(&field(value, name), 0)
}

fn uint_field(value: &JsValue, name: &str) -> Result<u64> {
    from_js::<u64>(&field(value, name))
        .map_err(|_| type_error(&format!("the {name} field is an unsigned integer")))
}

fn permission(value: &JsValue) -> Result<Permission> {
    let operations = from_js::<Vec<String>>(&field(value, "operations"))?;
    let capability = field(value, "capability");
    let capability = if capability.is_undefined() {
        None
    } else {
        Some(bytes_field(value, "capability")?)
    };
    Permission::new(
        hash(&string_field(value, "signature")?)?,
        operations,
        public_key(&string_field(value, "executor")?)?,
        capability,
    )
    .ok_or_else(|| {
        type_error("a permission's operations are operation names, nonempty and in ascending order")
    })
}

fn run_js(run: &Run) -> JsValue {
    let grant: Array = run
        .grant()
        .permissions()
        .iter()
        .map(|p| {
            let data = js_sys::Object::new();
            set(&data, "signature", &p.signature().to_string().into());
            let operations: Array = p.operations().iter().map(JsValue::from).collect();
            set(&data, "operations", &operations.into());
            set(&data, "executor", &p.executor().to_string().into());
            if let Some(c) = p.capability() {
                set(&data, "capability", &Uint8Array::from(c).into());
            }
            JsValue::from(data)
        })
        .collect();
    let data = js_sys::Object::new();
    set(&data, "program", &run.program().to_string().into());
    set(&data, "input", &cbor::to_js(run.input()));
    set(&data, "grant", &grant.into());
    data.into()
}

fn end(value: &JsValue) -> Result<End> {
    let result = field(value, "result");
    let stopped = field(value, "stopped");
    match (result.is_undefined(), stopped.is_undefined()) {
        (false, true) => Ok(End::Result(cbor::from_js(&result, 0)?)),
        (true, false) => Ok(End::Stopped(from_js::<Failure>(&stopped)?)),
        _ => Err(type_error("an end has one of result or stopped")),
    }
}

fn end_js(end: &End) -> JsValue {
    let data = js_sys::Object::new();
    match end {
        End::Result(v) => set(&data, "result", &cbor::to_js(v)),
        End::Stopped(f) => set(&data, "stopped", &to_js(f)),
    }
    data.into()
}

fn tree_head(value: &JsValue) -> Result<TreeHead> {
    let root = bytes_field(value, "root")?
        .try_into()
        .map_err(|_| type_error("a tree head's root is 32 bytes"))?;
    Ok(TreeHead {
        size: uint_field(value, "size")?,
        root,
    })
}

fn tree_head_js(head: &TreeHead) -> JsValue {
    let data = js_sys::Object::new();
    set(&data, "size", &JsValue::from(head.size));
    set(&data, "root", &Uint8Array::from(&head.root[..]).into());
    data.into()
}

fn outcome(value: &JsValue) -> Result<Outcome> {
    let outcome = from_js::<cronch_protocol::Outcome>(value)?;
    Outcome::of(&outcome)
        .map_err(rejection)?
        .ok_or_else(|| type_error("not an effects/v1 outcome"))
}

fn entry(value: &JsValue) -> Result<Entry> {
    let kind = string_field(value, "type")?;
    Ok(match kind.as_str() {
        effects::STARTED => Entry::Started {
            run: hash(&string_field(value, "run")?)?,
            program: hash(&string_field(value, "program")?)?,
            input: cbor_field(value, "input")?,
        },
        effects::REQUESTED => Entry::Requested {
            signature: hash(&string_field(value, "signature")?)?,
            operation: string_field(value, "operation")?,
            args: cbor_field(value, "args")?,
        },
        effects::ANSWERED => {
            let r = field(value, "receipt");
            Entry::Answered {
                response: cbor_field(value, "response")?,
                receipt: if r.is_undefined() {
                    None
                } else {
                    Some(Box::new(receipt(&r)?))
                },
            }
        }
        effects::HALTED => Entry::Halted {
            result: cbor_field(value, "result")?,
        },
        effects::STOPPED => Entry::Stopped {
            reason: from_js::<Failure>(&field(value, "reason"))?,
        },
        _ => return Err(type_error("not a transcript entry type")),
    })
}

fn entry_js(entry: &Entry) -> JsValue {
    let data = js_sys::Object::new();
    let kind = match entry {
        Entry::Started {
            run,
            program,
            input,
        } => {
            set(&data, "run", &run.to_string().into());
            set(&data, "program", &program.to_string().into());
            set(&data, "input", &cbor::to_js(input));
            effects::STARTED
        }
        Entry::Requested {
            signature,
            operation,
            args,
        } => {
            set(&data, "signature", &signature.to_string().into());
            set(&data, "operation", &operation.into());
            set(&data, "args", &cbor::to_js(args));
            effects::REQUESTED
        }
        Entry::Answered { response, receipt } => {
            set(&data, "response", &cbor::to_js(response));
            if let Some(r) = receipt {
                set(&data, "receipt", &to_js(&r.to_outcome()));
            }
            effects::ANSWERED
        }
        Entry::Halted { result } => {
            set(&data, "result", &cbor::to_js(result));
            effects::HALTED
        }
        Entry::Stopped { reason } => {
            set(&data, "reason", &to_js(reason));
            effects::STOPPED
        }
    };
    set(&data, "type", &kind.into());
    data.into()
}

/// Construct an effects/v1 run and sign it, as its principal, for `runner`, with `signed/v1`
/// required.
#[wasm_bindgen(js_name = effectsRunEnvelope, unchecked_return_type = "Envelope")]
pub fn effects_run_envelope(
    #[wasm_bindgen(unchecked_param_type = "EffectsRunData")] data: JsValue,
    nonce: &[u8],
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
    runner: &str,
) -> Result<JsValue> {
    let grant = Array::from(&field(&data, "grant"))
        .iter()
        .map(|p| permission(&p))
        .collect::<Result<Vec<_>>>()?;
    let grant = Grant::new(grant)
        .ok_or_else(|| type_error("a grant's permissions are in ascending order of signature"))?;
    let run = Run::new(
        hash(&string_field(&data, "program")?)?,
        cbor_field(&data, "input")?,
        grant,
    );
    let envelope = run
        .envelope(nonce.to_vec(), &secret_key(&secret)?, public_key(runner)?)
        .ok_or_else(|| type_error("ML-DSA-65 could not sign within its loop bound"))?;
    Envelope::decode(&envelope.encode()).map_err(rejection)?;
    Ok(to_js(&envelope))
}

/// The run in an envelope, if any. This validates its effects/v1 structure and its `signed/v1`
/// requirement, but does not authenticate the principal; `verifyEnvelope` does.
#[wasm_bindgen(js_name = effectsRunOf, unchecked_return_type = "EffectsRunData | undefined")]
pub fn effects_run_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let envelope =
        Envelope::decode(&from_js::<Envelope>(&envelope)?.encode()).map_err(rejection)?;
    effects::check(&envelope).map_err(rejection)?;
    let Payload::Call(call) = &envelope.payload else {
        return Ok(JsValue::UNDEFINED);
    };
    Ok(Run::of(call)
        .map_err(rejection)?
        .map_or(JsValue::UNDEFINED, |run| run_js(&run)))
}

/// Sign an outcome as the runner whose secret key is `secret`.
#[wasm_bindgen(js_name = effectsSignOutcome, unchecked_return_type = "Outcome")]
pub fn effects_sign_outcome(
    #[wasm_bindgen(unchecked_param_type = "EffectsOutcomeFields")] fields: JsValue,
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
) -> Result<JsValue> {
    let spent = from_js::<BTreeMap<String, u64>>(&field(&fields, "spent"))?;
    let outcome = effects::sign_outcome(
        &secret_key(&secret)?,
        hash(&string_field(&fields, "request")?)?,
        hash(&string_field(&fields, "program")?)?,
        end(&field(&fields, "end"))?,
        tree_head(&field(&fields, "transcript"))?,
        spent,
    )
    .ok_or_else(|| {
        type_error("spent in something that isn't a unit, or ML-DSA-65 could not sign")
    })?;
    Ok(to_js(&outcome.to_outcome()))
}

/// Parse an outcome into its typed fields. Throws if it is not an effects/v1 outcome.
#[wasm_bindgen(js_name = effectsOutcomeOf, unchecked_return_type = "EffectsOutcomeData")]
pub fn effects_outcome_of(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] value: JsValue,
) -> Result<JsValue> {
    let outcome = outcome(&value)?;
    let data = js_sys::Object::new();
    set(&data, "request", &outcome.request().to_string().into());
    set(&data, "program", &outcome.program().to_string().into());
    set(&data, "end", &end_js(outcome.end()));
    set(&data, "transcript", &tree_head_js(outcome.transcript()));
    let spent = js_sys::Object::new();
    for (unit, amount) in outcome.spent() {
        set(&spent, unit, &JsValue::from(*amount));
    }
    set(&data, "spent", &spent.into());
    set(&data, "runner", &outcome.runner().to_string().into());
    set(&data, "signature", &signatures_js(outcome.signature()));
    Ok(data.into())
}

/// Whether the outcome's signature verifies under its `runner`.
#[wasm_bindgen(js_name = effectsVerifyOutcome)]
pub fn effects_verify_outcome(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] value: JsValue,
) -> Result<bool> {
    Ok(effects::verify_outcome(&outcome(&value)?))
}

/// Accept a response to a run. Returns undefined for a failure, otherwise the verified outcome.
/// Throws if the requester must discard the response: it does not answer the run, or its outcome
/// names another request or program, or its signature does not verify. The caller still confirms
/// that the outcome's `runner` is the runner it chose.
#[wasm_bindgen(js_name = effectsAccept, unchecked_return_type = "Outcome | undefined")]
pub fn effects_accept(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] request: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Envelope")] response: JsValue,
) -> Result<JsValue> {
    let request = Envelope::decode(&from_js::<Envelope>(&request)?.encode()).map_err(rejection)?;
    effects::check(&request).map_err(rejection)?;
    let response =
        Envelope::decode(&from_js::<Envelope>(&response)?.encode()).map_err(rejection)?;
    effects::check(&response).map_err(rejection)?;
    let Payload::Response(response) = response.payload else {
        return Err(type_error("the response envelope carries a response"));
    };
    match effects::accept(&request, &response) {
        Ok(Some(outcome)) => Ok(to_js(&outcome.to_outcome())),
        Ok(None) => Ok(JsValue::UNDEFINED),
        Err(Discard::Invalid(e)) => Err(rejection(e)),
        Err(Discard::Mismatch(_)) => Err(rejection(Error::Invalid(
            "a response that does not match the run",
        ))),
        Err(Discard::OtherRequest) => {
            Err(rejection(Error::Invalid("an outcome of another request")))
        }
        Err(Discard::OtherProgram) => {
            Err(rejection(Error::Invalid("an outcome of another program")))
        }
        Err(Discard::BadSignature) => Err(rejection(Error::Invalid(
            "an outcome whose signature does not verify",
        ))),
    }
}

/// Check the effects/v1 structure in an envelope. Signature verification is separate.
#[wasm_bindgen(js_name = effectsCheck)]
pub fn effects_check(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<()> {
    let envelope =
        Envelope::decode(&from_js::<Envelope>(&envelope)?.encode()).map_err(rejection)?;
    effects::check(&envelope).map_err(rejection)
}

/// The encoding of a transcript entry: a leaf of the transcript's Merkle tree.
#[wasm_bindgen(js_name = effectsEncodeEntry)]
pub fn effects_encode_entry(
    #[wasm_bindgen(unchecked_param_type = "EffectsEntryData")] value: JsValue,
) -> Result<Vec<u8>> {
    let bytes = entry(&value)?.encode();
    Entry::decode(&bytes).map_err(rejection)?;
    Ok(bytes)
}

/// The entry that `bytes` encode. Throws a `CronchError` unless they are an entry's encoding.
#[wasm_bindgen(js_name = effectsDecodeEntry, unchecked_return_type = "EffectsEntryData")]
pub fn effects_decode_entry(bytes: &[u8]) -> Result<JsValue> {
    Ok(entry_js(&Entry::decode(bytes).map_err(rejection)?))
}

/// The head of the transcript whose entries' encodings are `entries`, in order. Throws a
/// `CronchError` if one is not an entry's encoding.
#[wasm_bindgen(js_name = effectsTranscriptHead, unchecked_return_type = "TreeHeadData")]
pub fn effects_transcript_head(
    #[wasm_bindgen(unchecked_param_type = "Uint8Array[]")] entries: Vec<JsValue>,
) -> Result<JsValue> {
    let encodings = entries
        .iter()
        .map(|e| {
            let bytes = e
                .dyn_ref::<Uint8Array>()
                .ok_or_else(|| type_error("an entry is a Uint8Array"))?
                .to_vec();
            Entry::decode(&bytes).map_err(rejection)?;
            Ok(bytes)
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(tree_head_js(&TreeHead::of(&encodings)))
}
