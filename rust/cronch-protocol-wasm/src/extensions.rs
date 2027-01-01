//! The extensions: `deadline/v1`, `budget/v1`, `jobs/v1`, `signed/v1` and `inclusion/v1`, each
//! read from and written to an envelope's structure, and `signed/v1`'s signatures of check
//! receipts.

use super::{from_js, rejection, set, to_js, type_error, valid_object, Result};
use cronch_protocol::budget::{self, Budget, Exhausted};
use cronch_protocol::deadline::Deadline;
use cronch_protocol::inclusion::{self, Carried, Proof, Request};
use cronch_protocol::jobs::{self, JobCall, JobId, JobResult, Status};
use cronch_protocol::signed::{self, Key, SecretKey, Signatures, Signed, ED25519, ML_DSA_65};
use cronch_protocol::{CheckResult, Envelope, Error, Failure, Hash, Object, Outcome};
use js_sys::Uint8Array;
use std::collections::BTreeMap;
use wasm_bindgen::prelude::*;

#[wasm_bindgen(typescript_custom_section)]
const TYPES: &'static str = r#"
export interface BudgetData {
  limits: Record<string, bigint>;
}

export type JobCallData = { kind: "poll" | "cancel"; job: Uint8Array };

export type JobResultData =
  | { kind: "job"; id: Uint8Array }
  | { kind: "running"; head?: Hash }
  | { kind: "finished"; head: Hash }
  | { kind: "failed"; failure: { type: "failure" } & Failure };

/** Each algorithm's 32-byte seed, under its JOSE name: at least one of them. */
export interface SecretKeyData {
  "Ed25519"?: Uint8Array;
  "ML-DSA-65"?: Uint8Array;
}

/** A `signed/v1` key's public keys, by algorithm: one or both. Made by `parseKey`. */
export interface KeyData {
  "Ed25519"?: Uint8Array;
  "ML-DSA-65"?: Uint8Array;
}

export interface SignedData {
  key: string;
  audience?: string;
  signature: { "Ed25519"?: Uint8Array; "ML-DSA-65"?: Uint8Array };
}
"#;

pub(crate) fn valid_envelope(value: &JsValue) -> Result<Envelope> {
    Envelope::decode(&from_js::<Envelope>(value)?.encode()).map_err(rejection)
}

fn envelope_js(envelope: &Envelope) -> Result<JsValue> {
    Envelope::decode(&envelope.encode()).map_err(rejection)?;
    Ok(to_js(envelope))
}

fn hash(text: &str) -> Result<Hash> {
    text.parse().map_err(|e| type_error(&format!("{e}")))
}

fn public_key(text: &str) -> Result<Key> {
    text.parse()
        .map_err(|_| type_error("a key is its encoding as lowercase hexadecimal digits"))
}

fn secret_key(secret: &JsValue) -> Result<SecretKey> {
    let seed = |name: &str| -> Result<Option<[u8; 32]>> {
        let value = js_sys::Reflect::get(secret, &name.into()).unwrap_or_default();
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

fn signatures_js(signatures: &Signatures) -> JsValue {
    let data = js_sys::Object::new();
    if let Some(s) = signatures.ed25519() {
        set(&data, ED25519, &Uint8Array::from(&s[..]).into());
    }
    if let Some(s) = signatures.ml_dsa_65() {
        set(&data, ML_DSA_65, &Uint8Array::from(&s[..]).into());
    }
    data.into()
}

fn job_id(bytes: Vec<u8>) -> Result<JobId> {
    JobId::new(bytes).ok_or_else(|| type_error("a job id is 16 to 64 bytes"))
}

fn failure(value: &JsValue) -> Result<Failure> {
    match from_js::<Outcome>(value)? {
        Outcome::Failure(f) => Ok(f),
        _ => Err(type_error("not a failure")),
    }
}

/// Throws a `CronchError` if `envelope` carries data for one of these extensions, or a call or
/// result of one, that doesn't match its definition, or an inclusion proof that doesn't hold:
/// the receiver discards such a message. It doesn't verify a signature; `verifyEnvelope` does.
#[wasm_bindgen(js_name = checkExtensions)]
pub fn check_extensions(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<()> {
    let e = valid_envelope(&envelope)?;
    Deadline::of(&e).map_err(rejection)?;
    Budget::of(&e).map_err(rejection)?;
    jobs::check(&e).map_err(rejection)?;
    Signed::of(&e).map_err(rejection)?;
    inclusion::check(&e).map_err(|d| match d {
        inclusion::Discard::Invalid(e) => rejection(e),
        _ => rejection(Error::Invalid("an inclusion proof that doesn't hold")),
    })?;
    cronch_protocol::execution::check(&e).map_err(rejection)?;
    cronch_protocol::effects::check(&e).map_err(rejection)?;
    Ok(())
}

/// The `deadline/v1` timeout `envelope` carries, in milliseconds, if any.
#[wasm_bindgen(js_name = deadlineOf)]
pub fn deadline_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<Option<u64>> {
    let d = Deadline::of(&valid_envelope(&envelope)?).map_err(rejection)?;
    Ok(d.map(|d| d.timeout_ms.get()))
}

/// `envelope` with a `deadline/v1` timeout of `timeout_ms`, required if `required`.
#[wasm_bindgen(js_name = withDeadline, unchecked_return_type = "Envelope")]
pub fn with_deadline(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    timeout_ms: u64,
    required: bool,
) -> Result<JsValue> {
    let mut e = valid_envelope(&envelope)?;
    Deadline::from_millis(timeout_ms)
        .ok_or_else(|| type_error("a timeout is at least 1 ms"))?
        .attach(&mut e, required);
    envelope_js(&e)
}

/// The `budget/v1` budget `envelope` carries, if any.
#[wasm_bindgen(js_name = budgetOf, unchecked_return_type = "BudgetData | undefined")]
pub fn budget_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let Some(b) = Budget::of(&valid_envelope(&envelope)?).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    let limits = js_sys::Object::new();
    for (unit, amount) in b.limits() {
        set(&limits, unit, &JsValue::from(*amount));
    }
    set(&data, "limits", &limits);
    Ok(data.into())
}

/// The units of `envelope`'s budget that it requires, which a responder must count.
#[wasm_bindgen(js_name = budgetRequiredUnits)]
pub fn budget_required_units(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<Vec<String>> {
    let e = valid_envelope(&envelope)?;
    let Some(b) = Budget::of(&e).map_err(rejection)? else {
        return Ok(Vec::new());
    };
    Ok(b.required_units(&e).into_iter().map(String::from).collect())
}

/// `envelope` with the `budget/v1` budget `budget`, requiring `budget/v1` if `required` and
/// each of `requiredUnits`, units the budget limits.
#[wasm_bindgen(js_name = withBudget, unchecked_return_type = "Envelope")]
pub fn with_budget(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    #[wasm_bindgen(unchecked_param_type = "BudgetData")] budget: JsValue,
    required: bool,
    #[wasm_bindgen(js_name = requiredUnits)] required_units: Vec<String>,
) -> Result<JsValue> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Data {
        limits: BTreeMap<String, u64>,
    }
    let data = from_js::<Data>(&budget)?;
    let b = Budget::new(data.limits).ok_or_else(|| type_error("not a budget/v1 budget"))?;
    if !required_units.iter().all(|u| b.limits().contains_key(u)) {
        return Err(type_error("a required unit that the budget doesn't limit"));
    }
    let mut e = valid_envelope(&envelope)?;
    let units: Vec<&str> = required_units.iter().map(String::as_str).collect();
    b.attach(&mut e, required, &units);
    envelope_js(&e)
}

/// The `budget/v1:exhausted` failure for `unit`, with what was spent if given.
#[wasm_bindgen(js_name = budgetExhausted, unchecked_return_type = "Outcome")]
pub fn budget_exhausted(
    unit: String,
    #[wasm_bindgen(unchecked_param_type = "Record<string, bigint> | undefined")] spent: JsValue,
) -> Result<JsValue> {
    if !budget::is_unit(&unit) {
        return Err(type_error("a unit is an extension name"));
    }
    let spent = match spent.is_undefined() {
        true => None,
        false => Some(from_js::<BTreeMap<String, u64>>(&spent)?),
    };
    let detail = budget::Detail::Exhausted(Exhausted { unit, spent });
    Ok(to_js(&Outcome::Failure(detail.failure())))
}

/// Whether `envelope` is a `solve` that offers to be answered with a job.
#[wasm_bindgen(js_name = jobsOffered)]
pub fn jobs_offered(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<bool> {
    jobs::offered(&valid_envelope(&envelope)?).map_err(rejection)
}

/// `envelope`, a `solve`, offering to be answered with a job.
#[wasm_bindgen(js_name = offerJobs, unchecked_return_type = "Envelope")]
pub fn offer_jobs(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let mut e = valid_envelope(&envelope)?;
    let cronch_protocol::Payload::Call(cronch_protocol::Call::Solve(solve)) = &e.payload else {
        return Err(type_error("only a solve offers jobs"));
    };
    let offered = jobs::solve_accepting_job(e.nonce.clone(), solve.goal().clone());
    for (namespace, data) in offered.ext {
        e.replace_data(namespace, data);
    }
    envelope_js(&e)
}

/// The `jobs/v1` call `envelope` carries, if any.
#[wasm_bindgen(js_name = jobCallOf, unchecked_return_type = "JobCallData | undefined")]
pub fn job_call_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let e = valid_envelope(&envelope)?;
    let cronch_protocol::Payload::Call(call) = &e.payload else {
        return Ok(JsValue::UNDEFINED);
    };
    let Some(call) = JobCall::of(call).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    let kind = match call {
        JobCall::Poll(_) => "poll",
        JobCall::Cancel(_) => "cancel",
    };
    set(&data, "kind", &kind.into());
    set(
        &data,
        "job",
        &Uint8Array::from(call.job().as_bytes()).into(),
    );
    Ok(data.into())
}

/// The call that polls or cancels a job.
#[wasm_bindgen(js_name = jobCall, unchecked_return_type = "Call")]
pub fn job_call(
    #[wasm_bindgen(unchecked_param_type = "JobCallData")] call: JsValue,
) -> Result<JsValue> {
    let field = |key: &str| js_sys::Reflect::get(&call, &key.into()).unwrap_or_default();
    let id = field("job")
        .dyn_into::<Uint8Array>()
        .map_err(|_| type_error("a job id is a Uint8Array"))?;
    let id = job_id(id.to_vec())?;
    let kind = field("kind").as_string().unwrap_or_default();
    let call = match kind.as_str() {
        "poll" => JobCall::Poll(id),
        "cancel" => JobCall::Cancel(id),
        _ => return Err(type_error("a job call is a poll or a cancel")),
    };
    Ok(to_js(&call.to_call()))
}

/// The result that answers a solve with a job, or a poll or a cancel with the job's status.
#[wasm_bindgen(js_name = jobResult, unchecked_return_type = "Outcome")]
pub fn job_result(
    #[wasm_bindgen(unchecked_param_type = "JobResultData")] result: JsValue,
) -> Result<JsValue> {
    let field = |key: &str| js_sys::Reflect::get(&result, &key.into()).unwrap_or_default();
    let text = |key: &str| field(key).as_string();
    let kind = text("kind").ok_or_else(|| type_error("a job result has a kind"))?;
    let result = match kind.as_str() {
        "job" => {
            let id = field("id")
                .dyn_into::<Uint8Array>()
                .map_err(|_| type_error("a job id is a Uint8Array"))?;
            JobResult::Job(job_id(id.to_vec())?)
        }
        "running" => JobResult::Status(Status::Running(
            text("head").as_deref().map(hash).transpose()?,
        )),
        "finished" => JobResult::Status(Status::Finished(hash(
            &text("head").ok_or_else(|| type_error("a finished job has a head"))?,
        )?)),
        "failed" => JobResult::Status(Status::Failed(failure(&field("failure"))?)),
        _ => return Err(type_error("not a kind of job result")),
    };
    Ok(to_js(&result.to_outcome()))
}

/// The `jobs/v1` result `outcome` is, if any.
#[wasm_bindgen(js_name = jobResultOf, unchecked_return_type = "JobResultData | undefined")]
pub fn job_result_of(
    #[wasm_bindgen(unchecked_param_type = "Outcome")] outcome: JsValue,
) -> Result<JsValue> {
    let outcome = from_js::<Outcome>(&outcome)?;
    let Some(result) = JobResult::of(&outcome).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    match result {
        JobResult::Job(id) => {
            set(&data, "kind", &"job".into());
            set(&data, "id", &Uint8Array::from(id.as_bytes()).into());
        }
        JobResult::Status(Status::Running(head)) => {
            set(&data, "kind", &"running".into());
            if let Some(head) = head {
                set(&data, "head", &head.to_string().into());
            }
        }
        JobResult::Status(Status::Finished(head)) => {
            set(&data, "kind", &"finished".into());
            set(&data, "head", &head.to_string().into());
        }
        JobResult::Status(Status::Failed(f)) => {
            set(&data, "kind", &"failed".into());
            set(&data, "failure", &to_js(&Outcome::Failure(f)));
        }
    }
    Ok(data.into())
}

/// The `signed/v1` data `envelope` carries, if any, without verifying it.
#[wasm_bindgen(js_name = signedOf, unchecked_return_type = "SignedData | undefined")]
pub fn signed_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<JsValue> {
    let Some(s) = Signed::of(&valid_envelope(&envelope)?).map_err(rejection)? else {
        return Ok(JsValue::UNDEFINED);
    };
    let data = js_sys::Object::new();
    set(&data, "key", &s.key().to_string().into());
    if let Some(audience) = s.audience() {
        set(&data, "audience", &audience.to_string().into());
    }
    set(&data, "signature", &signatures_js(s.signature()));
    Ok(data.into())
}

/// The bytes that a `signed/v1` signature of `envelope` by `key`, for `audience`, covers.
#[wasm_bindgen(js_name = signedBytes)]
pub fn signed_bytes(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    key: &str,
    audience: Option<String>,
) -> Result<Vec<u8>> {
    let audience = audience.as_deref().map(public_key).transpose()?;
    Ok(signed::signed_bytes(
        &valid_envelope(&envelope)?,
        &public_key(key)?,
        audience.as_ref(),
    ))
}

/// The key of the private keys `secret`.
#[wasm_bindgen(js_name = publicKey)]
pub fn public_key_of(
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
) -> Result<String> {
    Ok(signed::public_key(&secret_key(&secret)?).to_string())
}

/// The public keys of the key whose text form is `key`, by algorithm. Throws a `TypeError` unless
/// `key` is a key's text form: the lowercase hex of its one canonical encoding, a map of one or
/// both of `Ed25519` (32 bytes) and `ML-DSA-65` (1952 bytes).
#[wasm_bindgen(js_name = parseKey, unchecked_return_type = "KeyData")]
pub fn parse_key(key: &str) -> Result<JsValue> {
    let key = public_key(key)?;
    let data = js_sys::Object::new();
    if let Some(k) = key.ed25519() {
        set(&data, ED25519, &Uint8Array::from(&k[..]).into());
    }
    if let Some(k) = key.ml_dsa_65() {
        set(&data, ML_DSA_65, &Uint8Array::from(&k[..]).into());
    }
    Ok(data.into())
}

/// `envelope`, signed with the private keys `secret`, for `audience` if given, and with
/// `signed/v1` required if `required`.
#[wasm_bindgen(js_name = signEnvelope, unchecked_return_type = "Envelope")]
pub fn sign_envelope(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
    audience: Option<String>,
    required: bool,
) -> Result<JsValue> {
    let audience = audience.as_deref().map(public_key).transpose()?;
    let mut e = valid_envelope(&envelope)?;
    signed::sign(&mut e, &secret_key(&secret)?, audience, required)
        .ok_or_else(|| type_error("ML-DSA-65 could not sign within its loop bound"))?;
    envelope_js(&e)
}

/// The key that signed `envelope`, or `undefined` if it is unsigned. `receiver` holds the
/// receiver's own keys, against which any audience is checked. Throws a `CronchError` if the
/// receiver must discard the message.
#[wasm_bindgen(js_name = verifyEnvelope)]
pub fn verify_envelope(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    receiver: Vec<String>,
) -> Result<Option<String>> {
    let receiver = receiver
        .iter()
        .map(|k| public_key(k))
        .collect::<Result<Vec<_>>>()?;
    match signed::verify(&valid_envelope(&envelope)?, &receiver) {
        Ok(key) => Ok(key.map(|k| k.to_string())),
        Err(signed::Discard::Invalid(e)) => Err(rejection(e)),
        Err(_) => Err(rejection(Error::Invalid("a signature that doesn't verify"))),
    }
}

/// The check receipt that says `checker` returned `result` on `construction` against `goal`,
/// signed with the private keys `secret`.
#[wasm_bindgen(js_name = signCheckReceipt, unchecked_return_type = "CronchObject")]
pub fn sign_check_receipt(
    #[wasm_bindgen(unchecked_param_type = "Hash")] construction: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] goal: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] checker: &str,
    #[wasm_bindgen(unchecked_param_type = "CheckResult")] result: JsValue,
    #[wasm_bindgen(unchecked_param_type = "SecretKeyData")] secret: JsValue,
) -> Result<JsValue> {
    let receipt = signed::sign_check_receipt(
        hash(construction)?,
        hash(goal)?,
        hash(checker)?,
        from_js::<CheckResult>(&result)?,
        &secret_key(&secret)?,
    )
    .ok_or_else(|| type_error("ML-DSA-65 could not sign within its loop bound"))?;
    Ok(to_js(&Object::CheckReceipt(receipt)))
}

/// The key that signed the check receipt `object`, or the check run `object`, the form of a check
/// receipt that earlier versions of the protocol wrote. Throws a `CronchError` if `object` is
/// neither or its signatures do not verify, so that a node must not trust it.
#[wasm_bindgen(js_name = verifyCheckReceipt)]
pub fn verify_check_receipt(
    #[wasm_bindgen(unchecked_param_type = "CronchObject")] object: JsValue,
) -> Result<String> {
    let verified = match valid_object(&object)? {
        Object::CheckReceipt(receipt) => signed::verify_check_receipt(&receipt),
        Object::CheckRun(run) => signed::verify_check_run(&run),
        _ => return Err(rejection(Error::Invalid("not a check receipt"))),
    };
    match verified {
        Ok(key) => Ok(key.to_string()),
        Err(signed::Discard::Invalid(e)) => Err(rejection(e)),
        Err(_) => Err(rejection(Error::Invalid("a signature that doesn't verify"))),
    }
}

/// The root `envelope`, a `fetch`, asks an inclusion proof for, if any.
#[wasm_bindgen(js_name = inclusionRequestOf, unchecked_return_type = "Hash | undefined")]
pub fn inclusion_request_of(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
) -> Result<Option<String>> {
    match inclusion::check(&valid_envelope(&envelope)?) {
        Ok(Carried::Request(r)) => Ok(Some(r.root.to_string())),
        Ok(_) => Ok(None),
        Err(inclusion::Discard::Invalid(e)) => Err(rejection(e)),
        Err(_) => Err(rejection(Error::Invalid(
            "an inclusion proof that doesn't hold",
        ))),
    }
}

/// A `fetch` of `subject` that asks for the proof that it is included in `root`.
#[wasm_bindgen(js_name = inclusionFetch, unchecked_return_type = "Envelope")]
pub fn inclusion_fetch(
    nonce: Vec<u8>,
    #[wasm_bindgen(unchecked_param_type = "Hash")] subject: &str,
    #[wasm_bindgen(unchecked_param_type = "Hash")] root: &str,
) -> Result<JsValue> {
    envelope_js(&Request { root: hash(root)? }.fetch(nonce, hash(subject)?))
}

/// `envelope`, carrying the inclusion proof for `chain`, which runs from the root to the
/// envelope's object. Throws if some object in `chain` doesn't hold the next one's hash.
#[wasm_bindgen(js_name = withInclusionProof, unchecked_return_type = "Envelope")]
pub fn with_inclusion_proof(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] envelope: JsValue,
    #[wasm_bindgen(unchecked_param_type = "CronchObject[]")] chain: Vec<JsValue>,
) -> Result<JsValue> {
    let chain = chain
        .iter()
        .map(valid_object)
        .collect::<Result<Vec<Object>>>()?;
    let refs: Vec<&Object> = chain.iter().collect();
    let proof = Proof::from_chain(&refs)
        .ok_or_else(|| type_error("an object in the chain doesn't hold the next one's hash"))?;
    let mut e = valid_envelope(&envelope)?;
    e.replace_data(inclusion::NAMESPACE.to_string(), proof.encode());
    inclusion::check(&e)
        .map_err(|_| type_error("the chain doesn't end at the envelope's object"))?;
    envelope_js(&e)
}

/// Whether `response` proves that its object is part of the root `request` asked about. Throws a
/// `CronchError` if the requester must discard the response.
#[wasm_bindgen(js_name = included)]
pub fn included(
    #[wasm_bindgen(unchecked_param_type = "Envelope")] request: JsValue,
    #[wasm_bindgen(unchecked_param_type = "Envelope")] response: JsValue,
) -> Result<bool> {
    inclusion::included(&valid_envelope(&request)?, &valid_envelope(&response)?)
        .map_err(|_| rejection(Error::Invalid("a response the requester discards")))
}
