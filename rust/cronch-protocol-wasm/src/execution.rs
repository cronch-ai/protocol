//! The `execution/v1` extension: typed perform envelopes and signed execution receipts.

use super::{from_js, rejection, set, to_js, type_error, Result};
use cronch_protocol::execution::{self, Discard, Perform, Receipt};
use cronch_protocol::signed::{Key, SecretKey, ED25519, ML_DSA_65};
use cronch_protocol::{Envelope, Error, Hash, Outcome, Payload};
use js_sys::{Array, Reflect, Uint8Array};
use wasm_bindgen::prelude::*;
use wasm_bindgen::JsCast;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
/** Opaque arguments, capability and idempotency key for an execution/v1 perform. */
export interface ExecutionPerformData {
  effectSignature: Hash;
  operation: string;
  args: Uint8Array;
  capability: Uint8Array;
  idempotencyKey: Uint8Array;
}

/** The fields of a parsed, signed execution/v1 receipt. */
export interface ExecutionReceiptData {
  request: Hash;
  response: Uint8Array;
  executor: string;
  performedAtMs: bigint;
  attestation?: Uint8Array;
  subcontracts: Outcome[];
  signature: { "Ed25519"?: Uint8Array; "ML-DSA-65"?: Uint8Array };
}
"#;

pub(crate) fn hash(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

pub(crate) fn public_key(text: &str) -> Result<Key> {
    text.parse()
        .map_err(|_| type_error("a key is its encoding as lowercase hexadecimal digits"))
}

pub(crate) fn secret_key(secret: &JsValue) -> Result<SecretKey> {
    let seed = |name: &str| -> Result<Option<[u8; 32]>> {
        let value = Reflect::get(secret, &name.into()).unwrap_or_default();
        if value.is_undefined() {
            return Ok(None);
        }
        let bytes = value
            .dyn_into::<Uint8Array>()
            .map_err(|_| type_error("a seed is a Uint8Array"))?
            .to_vec();
        bytes
            .try_into()
            .map(Some)
            .map_err(|_| type_error("a seed is 32 bytes"))
    };
    SecretKey::new(seed(ED25519)?, seed(ML_DSA_65)?)
        .ok_or_else(|| type_error("a secret key has a seed of Ed25519, ML-DSA-65 or both"))
}

pub(crate) fn string_field(value: &JsValue, name: &str) -> Result<String> {
    Reflect::get(value, &name.into())
        .unwrap_or_default()
        .as_string()
        .ok_or_else(|| type_error(&format!("the {name} field is a string")))
}

pub(crate) fn bytes_field(value: &JsValue, name: &str) -> Result<Vec<u8>> {
    Reflect::get(value, &name.into())
        .unwrap_or_default()
        .dyn_into::<Uint8Array>()
        .map(|bytes| bytes.to_vec())
        .map_err(|_| type_error(&format!("the {name} field is a Uint8Array")))
}

pub(crate) fn signatures_js(signatures: &cronch_protocol::signed::Signatures) -> JsValue {
    let data = js_sys::Object::new();
    if let Some(signature) = signatures.ed25519() {
        set(&data, ED25519, &Uint8Array::from(&signature[..]).into());
    }
    if let Some(signature) = signatures.ml_dsa_65() {
        set(&data, ML_DSA_65, &Uint8Array::from(&signature[..]).into());
    }
    data.into()
}

pub(crate) fn receipt(outcome: &JsValue) -> Result<Receipt> {
    let outcome = from_js::<Outcome>(outcome)?;
    Receipt::of(&outcome)
        .map_err(rejection)?
        .ok_or_else(|| type_error("not an execution/v1 receipt"))
}

/// Construct and sign an execution/v1 perform envelope for `executor`.
///
/// The argument, capability and idempotency key are opaque bytes. The protocol validates the
/// envelope structure and requires signed/v1; the receiver must still call verifyEnvelope with
/// its own key to authenticate the requester and check the audience.
#[wasm_bindgen(js_name = executionPerformEnvelope, unchecked_return_type = "Envelope")]
pub fn execution_perform_envelope(
    #[wasm_bindgen(unchecked_param_type = "ExecutionPerformData")] data: JsValue,
    nonce: &[u8],
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
    executor: &str,
) -> Result<JsValue> {
    let perform = Perform::new(
        hash(&string_field(&data, "effectSignature")?)?,
        string_field(&data, "operation")?,
        bytes_field(&data, "args")?,
        bytes_field(&data, "capability")?,
        bytes_field(&data, "idempotencyKey")?,
    )
    .ok_or_else(|| {
        type_error("an operation is nonempty and an idempotency key is 16 to 64 bytes")
    })?;
    let envelope = perform
        .envelope(nonce.to_vec(), &secret_key(&secret)?, public_key(executor)?)
        .ok_or_else(|| type_error("ML-DSA-65 could not sign within its loop bound"))?;
    Envelope::decode(&envelope.encode()).map_err(rejection)?;
    Ok(to_js(&envelope))
}

/// The perform data in an envelope, if any. This validates execution/v1 structure and its
/// signed/v1 requirement, but does not authenticate the sender; use verifyEnvelope for that.
#[wasm_bindgen(
    js_name = executionPerformOf,
    unchecked_return_type = "ExecutionPerformData | undefined"
)]
pub fn execution_perform_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let envelope =
        Envelope::decode(&from_js::<Envelope>(&envelope)?.encode()).map_err(rejection)?;
    execution::check(&envelope).map_err(rejection)?;
    let Payload::Call(call) = &envelope.payload else {
        return Ok(JsValue::UNDEFINED);
    };
    let Some(perform) = Perform::of(call).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    set(
        &data,
        "effectSignature",
        &perform.effect_signature().to_string().into(),
    );
    set(&data, "operation", &perform.operation().into());
    set(&data, "args", &Uint8Array::from(perform.args()).into());
    set(
        &data,
        "capability",
        &Uint8Array::from(perform.capability()).into(),
    );
    set(
        &data,
        "idempotencyKey",
        &Uint8Array::from(perform.idempotency_key()).into(),
    );
    Ok(data.into())
}

/// Sign a receipt only after the executor has produced a response. Each subcontract must itself
/// be a valid, signed execution receipt.
#[wasm_bindgen(js_name = executionSignReceipt, unchecked_return_type = "Outcome")]
pub fn execution_sign_receipt(
    #[wasm_bindgen(unchecked_param_type = "Hash")] request: &str,
    response: &[u8],
    performed_at_ms: u64,
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Uint8Array | undefined")] attestation: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Outcome[]")] subcontracts: Vec<JsValue>,
) -> Result<JsValue> {
    let attestation = if attestation.is_undefined() {
        None
    } else {
        Some(
            attestation
                .dyn_into::<Uint8Array>()
                .map_err(|_| type_error("an attestation is a Uint8Array"))?
                .to_vec(),
        )
    };
    let subcontracts = subcontracts
        .iter()
        .map(|outcome| {
            let subcontract = receipt(outcome)?;
            if !execution::verify_receipt(&subcontract) {
                return Err(type_error("a subcontract receipt has an invalid signature"));
            }
            Ok(subcontract)
        })
        .collect::<Result<Vec<_>>>()?;
    let receipt = execution::sign_receipt(
        &secret_key(&secret)?,
        hash(request)?,
        response.to_vec(),
        performed_at_ms,
        attestation,
        subcontracts,
    )
    .ok_or_else(|| type_error("ML-DSA-65 could not sign within its loop bound"))?;
    Ok(to_js(&receipt.to_outcome()))
}

/// Parse a receipt outcome into its typed fields. Throws if the outcome is not a receipt.
#[wasm_bindgen(js_name = executionReceiptOf, unchecked_return_type = "ExecutionReceiptData")]
pub fn execution_receipt_of(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<JsValue> {
    let receipt = receipt(&outcome)?;
    let data = js_sys::Object::new();
    set(&data, "request", &receipt.request().to_string().into());
    set(
        &data,
        "response",
        &Uint8Array::from(receipt.response()).into(),
    );
    set(&data, "executor", &receipt.executor().to_string().into());
    set(
        &data,
        "performedAtMs",
        &JsValue::from(receipt.performed_at_ms()),
    );
    if let Some(attestation) = receipt.attestation() {
        set(&data, "attestation", &Uint8Array::from(attestation).into());
    }
    let subcontracts: Array = receipt
        .subcontracts()
        .iter()
        .map(|r| to_js(&r.to_outcome()))
        .collect();
    set(&data, "subcontracts", &subcontracts.into());
    set(&data, "signature", &signatures_js(receipt.signature()));
    Ok(data.into())
}

/// Whether the receipt and every subcontract receipt has a valid executor signature.
#[wasm_bindgen(js_name = executionVerifyReceipt)]
pub fn execution_verify_receipt(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<bool> {
    let receipt = receipt(&outcome)?;
    Ok(execution::verify_receipt(&receipt))
}

/// Accept a response to a perform. Earlier request hashes are permitted only when the caller
/// knows they were requests with the same idempotency key. Returns undefined for a protocol
/// failure outcome, otherwise the verified receipt outcome. Throws when the response is invalid.
#[wasm_bindgen(js_name = executionAccept, unchecked_return_type = "Outcome | undefined")]
pub fn execution_accept(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] request: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Envelope")] response: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Hash[]")] earlier_request_hashes: Vec<String>,
) -> Result<JsValue> {
    let request = Envelope::decode(&from_js::<Envelope>(&request)?.encode()).map_err(rejection)?;
    execution::check(&request).map_err(rejection)?;
    let response =
        Envelope::decode(&from_js::<Envelope>(&response)?.encode()).map_err(rejection)?;
    execution::check(&response).map_err(rejection)?;
    let Payload::Response(response) = response.payload else {
        return Err(type_error("the response envelope carries a response"));
    };
    let earlier = earlier_request_hashes
        .iter()
        .map(|h| hash(h))
        .collect::<Result<Vec<_>>>()?;
    match execution::accept(&request, &response, &earlier) {
        Ok(Some(receipt)) => Ok(to_js(&receipt.to_outcome())),
        Ok(None) => Ok(JsValue::UNDEFINED),
        Err(Discard::Invalid(e)) => Err(rejection(e)),
        Err(Discard::Mismatch(_)) => Err(rejection(Error::Invalid(
            "a response that does not match the perform request",
        ))),
        Err(Discard::OtherRequest) => Err(rejection(Error::Invalid(
            "a receipt for a request not sent with this idempotency key",
        ))),
        Err(Discard::BadSignature) => Err(rejection(Error::Invalid(
            "a receipt or subcontract receipt with an invalid signature",
        ))),
    }
}

/// Check the execution/v1 structure in an envelope. Signature verification is separate.
#[wasm_bindgen(js_name = executionCheck)]
pub fn execution_check(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<()> {
    let envelope =
        Envelope::decode(&from_js::<Envelope>(&envelope)?.encode()).map_err(rejection)?;
    execution::check(&envelope).map_err(rejection)
}
