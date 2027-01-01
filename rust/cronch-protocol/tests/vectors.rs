//! Checks this crate against the conformance vectors in `vectors/`, every valid vector against
//! `spec/core.cddl`, and its extension data against the extension's CDDL.

use cronch_protocol::{cbor, Envelope, Error, Object, Outcome, Payload, Response};
use serde::Deserialize;
#[cfg(any(feature = "http", feature = "lean4"))]
use std::collections::BTreeSet;
use std::path::PathBuf;

#[derive(Deserialize)]
struct File {
    vectors: Vec<Vector>,
}

#[cfg(feature = "inclusion")]
#[derive(Deserialize)]
struct InclusionFile {
    vectors: Vec<InclusionVector>,
}

#[cfg(feature = "inclusion")]
#[derive(Deserialize)]
struct InclusionVector {
    name: String,
    kind: String,
    hex: String,
    valid: bool,
    subject: Option<String>,
    root: Option<String>,
    request_hash: Option<String>,
    error: Option<String>,
}

#[derive(Deserialize)]
struct Vector {
    name: String,
    hex: String,
    valid: bool,
    hash: Option<String>,
    links: Option<Vec<String>>,
    request_hash: Option<String>,
    error: Option<String>,
    not_understood: Option<Vec<String>>,
    missing: Option<Vec<String>>,
    discard: Option<bool>,
    #[cfg_attr(not(feature = "deadline"), allow(dead_code))]
    timeout_ms: Option<u64>,
    #[cfg_attr(not(feature = "crypto"), allow(dead_code))]
    key: Option<String>,
    #[cfg_attr(not(feature = "crypto"), allow(dead_code))]
    signed_bytes: Option<String>,
    #[cfg_attr(not(feature = "crypto"), allow(dead_code))]
    receiver: Option<String>,
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load(name: &str) -> Vec<Vector> {
    let text = std::fs::read_to_string(root().join("vectors").join(name)).unwrap();
    serde_json::from_str::<File>(&text).unwrap().vectors
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[cfg_attr(not(feature = "signed"), allow(dead_code))]
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The spec's CDDL, with `rule` as the root to validate against.
fn cddl(rule: &str) -> String {
    let spec = std::fs::read_to_string(root().join("spec/core.cddl")).unwrap();
    // The `cddl` crate cannot validate a map key against a `.regexp` type (it can an array
    // item), so `ext`'s keys are checked as text here. The decoder checks the namespace rule,
    // and the vectors test it.
    let original = "extensions = { * namespace => bstr }";
    assert!(spec.contains(original));
    let spec = spec.replace(original, "extensions = { * tstr => bstr }");
    format!("root = {rule}\n{spec}")
}

fn conforms(rule: &str, bytes: &[u8]) -> bool {
    cddl::validate_cbor_from_slice(&cddl(rule), bytes, None).is_ok()
}

#[cfg(any(feature = "deadline", feature = "crypto"))]
fn extension_conforms(file: &str, rule: &str, bytes: &[u8]) -> bool {
    let spec = std::fs::read_to_string(root().join("spec").join(file)).unwrap();
    cddl::validate_cbor_from_slice(&format!("root = {rule}\n{spec}"), bytes, None).is_ok()
}

#[cfg(feature = "deadline")]
#[test]
fn deadline() {
    use cronch_protocol::{deadline, Deadline};

    for v in load("deadline-v1.json") {
        let envelope = Envelope::decode(&unhex(&v.hex)).unwrap();
        let data = envelope.data(deadline::NAMESPACE).unwrap();
        match Deadline::of(&envelope) {
            Ok(Some(d)) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                assert_eq!(&d.encode(), data, "re-encoded differently: {}", v.name);
                assert_eq!(
                    Some(d.timeout_ms.get()),
                    v.timeout_ms,
                    "timeout: {}",
                    v.name
                );
                assert!(
                    extension_conforms("deadline-v1.cddl", "deadline", data),
                    "doesn't match the CDDL: {}",
                    v.name
                );
            }
            Ok(None) => panic!("no deadline: {}", v.name),
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some("invalid"), "error: {}", v.name);
                if cbor::decode(data).is_some() {
                    assert!(
                        !extension_conforms("deadline-v1.cddl", "deadline", data),
                        "matches the CDDL: {}",
                        v.name
                    );
                }
            }
        }
    }
}

#[cfg(feature = "crypto")]
#[test]
fn signed() {
    use cronch_protocol::{signed, Key, Signed};
    for v in load("signed-v1.json") {
        let envelope = Envelope::decode(&unhex(&v.hex)).unwrap();
        let data = envelope.data(signed::NAMESPACE).unwrap();
        let receiver: Vec<Key> = v.receiver.iter().map(|k| k.parse().unwrap()).collect();
        match signed::verify(&envelope, &receiver) {
            Ok(Some(key)) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                let decoded = Signed::decode(data).unwrap();
                assert_eq!(
                    &decoded.encode(),
                    data,
                    "re-encoded differently: {}",
                    v.name
                );
                assert_eq!(Some(key.to_string()), v.key, "key: {}", v.name);
                assert_eq!(
                    Some(hex(&signed::signed_bytes(
                        &envelope,
                        decoded.key(),
                        decoded.audience()
                    ))),
                    v.signed_bytes,
                    "signed bytes: {}",
                    v.name
                );
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                assert!(
                    extension_conforms("signed-v1.cddl", "signed", data),
                    "doesn't match the CDDL: {}",
                    v.name
                );
            }
            Ok(None) => panic!("unsigned: {}", v.name),
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                let kind = match e {
                    signed::Discard::BadSignature => "signature",
                    signed::Discard::WrongAudience => "audience",
                    signed::Discard::Invalid(_) => "invalid",
                };
                assert_eq!(v.error.as_deref(), Some(kind), "error: {}", v.name);
                // That `signature` has the same algorithms as `key` is beyond the CDDL.
                let beyond_cddl = [
                    "a key of both algorithms with only an Ed25519 signature",
                    "an Ed25519 key with an ML-DSA-65 signature as well",
                ];
                assert_eq!(
                    extension_conforms("signed-v1.cddl", "signed", data),
                    kind != "invalid" || beyond_cddl.contains(&v.name.as_str()),
                    "CDDL: {}",
                    v.name
                );
            }
        }
    }
}

#[cfg(feature = "crypto")]
#[test]
fn signed_check_receipts() {
    use cronch_protocol::{signed, Key, Object, Signed};
    for v in load("signed-v1-check-receipts.json") {
        let bytes = unhex(&v.hex);
        let object = Object::decode(&bytes).unwrap();
        let (verified, signed, rule) = match &object {
            Object::CheckReceipt(r) => (
                signed::verify_check_receipt(r),
                r.signed.clone(),
                "check-receipt",
            ),
            Object::CheckRun(r) => (signed::verify_check_run(r), r.signed.clone(), "check-run"),
            _ => panic!("neither a check receipt nor a check run: {}", v.name),
        };
        let signed_bytes_of = |key: &Key| match &object {
            Object::CheckReceipt(r) => signed::check_receipt_signed_bytes(r, key),
            Object::CheckRun(r) => signed::check_run_signed_bytes(r, key),
            _ => unreachable!(),
        };
        assert!(conforms(rule, &bytes), "core CDDL: {}", v.name);
        match verified {
            Ok(key) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                let decoded = Signed::decode(&signed).unwrap();
                assert_eq!(
                    decoded.encode(),
                    signed,
                    "re-encoded differently: {}",
                    v.name
                );
                assert_eq!(Some(key.to_string()), v.key, "key: {}", v.name);
                assert_eq!(
                    Some(hex(&signed_bytes_of(&key))),
                    v.signed_bytes,
                    "signed bytes: {}",
                    v.name
                );
                assert_eq!(
                    Some(object.content_hash().to_string()),
                    v.hash,
                    "hash: {}",
                    v.name
                );
                assert!(
                    extension_conforms("signed-v1.cddl", "check-receipt-signed", &signed),
                    "doesn't match the CDDL: {}",
                    v.name
                );
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                let kind = match e {
                    signed::Discard::BadSignature => "signature",
                    signed::Discard::Invalid(_) => "invalid",
                    signed::Discard::WrongAudience => panic!("an audience: {}", v.name),
                };
                assert_eq!(v.error.as_deref(), Some(kind), "error: {}", v.name);
                // That `signature` has the same algorithms as `key` is beyond the CDDL.
                let beyond_cddl = "a key of both algorithms with only an Ed25519 signature";
                assert_eq!(
                    extension_conforms("signed-v1.cddl", "check-receipt-signed", &signed),
                    kind != "invalid" || v.name == beyond_cddl,
                    "CDDL: {}",
                    v.name
                );
            }
        }
    }
}

#[test]
fn cbor() {
    for v in load("cbor.json") {
        let bytes = unhex(&v.hex);
        match cbor::decode(&bytes) {
            Some(value) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                assert_eq!(
                    cbor::encode(&value),
                    bytes,
                    "re-encoded differently: {}",
                    v.name
                );
            }
            None => assert!(!v.valid, "rejected a valid vector: {}", v.name),
        }
    }
}

#[test]
fn objects() {
    for v in load("objects.json") {
        let bytes = unhex(&v.hex);
        match Object::decode(&bytes) {
            Ok(object) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                assert_eq!(object.encode(), bytes, "re-encoded differently: {}", v.name);
                assert_eq!(
                    Some(object.content_hash().to_string()),
                    v.hash,
                    "hash: {}",
                    v.name
                );
                let links: Vec<String> = object.links().iter().map(|h| h.to_string()).collect();
                assert_eq!(Some(links), v.links, "links: {}", v.name);
                assert!(
                    conforms("object", &bytes),
                    "doesn't match the CDDL: {}",
                    v.name
                );
            }
            Err(_) => assert!(!v.valid, "rejected a valid vector: {}", v.name),
        }
    }
}

#[test]
fn messages() {
    for v in load("messages.json") {
        let bytes = unhex(&v.hex);
        match Envelope::decode(&bytes) {
            Ok(envelope) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                assert_eq!(
                    envelope.encode(),
                    bytes,
                    "re-encoded differently: {}",
                    v.name
                );
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                assert!(
                    conforms("message", &bytes),
                    "doesn't match the CDDL: {}",
                    v.name
                );
                let failure = match &envelope.payload {
                    Payload::Response(Response {
                        result: Outcome::Failure(f),
                        ..
                    }) => Some(f),
                    _ => None,
                };
                match failure.and_then(|f| f.not_understood()) {
                    Some(Ok(names)) => {
                        assert_eq!(v.not_understood, Some(names), "{}", v.name);
                        assert_eq!(v.discard, None, "{}", v.name);
                        if let Some(d) = &failure.unwrap().detail {
                            assert!(conforms("unsupported-detail", d), "CDDL: {}", v.name);
                        }
                    }
                    Some(Err(_)) => {
                        assert_eq!(v.discard, Some(true), "{}", v.name);
                        assert_eq!(v.not_understood, None, "{}", v.name);
                    }
                    None => assert!(v.not_understood.is_none()),
                }
                match failure.and_then(|f| f.lacks()) {
                    Some(Ok(hashes)) => {
                        let hashes: Vec<String> = hashes.iter().map(|h| h.to_string()).collect();
                        assert_eq!(v.missing, Some(hashes), "{}", v.name);
                        assert_eq!(v.discard, None, "{}", v.name);
                        let d = failure.unwrap().detail.as_ref().unwrap();
                        assert!(conforms("missing-detail", d), "CDDL: {}", v.name);
                    }
                    Some(Err(_)) => {
                        assert_eq!(v.discard, Some(true), "{}", v.name);
                        assert_eq!(v.missing, None, "{}", v.name);
                    }
                    None => assert!(v.missing.is_none()),
                }
                let malformed = failure.is_some_and(|f| {
                    matches!(f.not_understood(), Some(Err(_))) || matches!(f.lacks(), Some(Err(_)))
                });
                assert_eq!(v.discard.is_some(), malformed, "{}", v.name);
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                let kind = match e {
                    Error::UnsupportedVersion(_) => "unsupported_version",
                    _ => "invalid",
                };
                assert_eq!(v.error.as_deref(), Some(kind), "error: {}", v.name);
            }
        }
    }
}

#[cfg(feature = "inclusion")]
fn conforms_to_inclusion(rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec/inclusion-v1.cddl")).unwrap();
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(feature = "inclusion")]
#[test]
fn inclusion() {
    use cronch_protocol::inclusion::{self, Carried, Discard, Proof, Request, NAMESPACE};
    use cronch_protocol::Hash;

    let text = std::fs::read_to_string(root().join("vectors/inclusion-v1.json")).unwrap();
    let vectors = serde_json::from_str::<InclusionFile>(&text)
        .unwrap()
        .vectors;
    for v in vectors {
        let bytes = unhex(&v.hex);
        let expected: Option<Hash> = v.root.as_deref().map(|r| r.parse().unwrap());
        let got: Result<(), &str> = match v.kind.as_str() {
            "proof" => Proof::decode(&bytes).map_err(|_| "invalid").and_then(|p| {
                assert_eq!(p.encode(), bytes, "re-encoded differently: {}", v.name);
                let subject = Object::decode(&unhex(v.subject.as_ref().unwrap())).unwrap();
                p.verify_root(&subject.content_hash(), &expected.unwrap())
                    .map_err(|_| "unproven")
            }),
            "request" => Request::decode(&bytes).map_err(|_| "invalid").map(|r| {
                assert_eq!(r.encode(), bytes, "re-encoded differently: {}", v.name);
                assert_eq!(Some(r.root), expected, "root: {}", v.name);
            }),
            "message" => {
                let envelope = Envelope::decode(&bytes).unwrap();
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                match inclusion::check(&envelope) {
                    Ok(Carried::Proof(_, r)) if expected.is_some_and(|e| e != r) => Err("unproven"),
                    Ok(_) => Ok(()),
                    Err(Discard::Unproven(_)) => Err("unproven"),
                    Err(_) => Err("invalid"),
                }
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        match got {
            Ok(()) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                let (rule, data) = match v.kind.as_str() {
                    "message" => {
                        assert!(conforms("message", &bytes), "CDDL: {}", v.name);
                        let envelope = Envelope::decode(&bytes).unwrap();
                        match envelope.data(NAMESPACE) {
                            Some(data) => ("inclusion-data", data.clone()),
                            None => continue,
                        }
                    }
                    "proof" => {
                        assert!(!conforms_to_inclusion("inclusion-request", &bytes));
                        ("inclusion-proof", bytes)
                    }
                    _ => ("inclusion-request", bytes),
                };
                assert!(
                    conforms_to_inclusion(rule, &data),
                    "doesn't match the CDDL: {}",
                    v.name
                );
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some(e), "error: {}", v.name);
            }
        }
    }
}

#[cfg(feature = "budget")]
#[derive(Deserialize)]
struct BudgetFile {
    vectors: Vec<BudgetVector>,
}

#[cfg(feature = "budget")]
#[derive(Deserialize)]
struct BudgetVector {
    name: String,
    kind: String,
    hex: String,
    valid: bool,
    limits: Option<std::collections::BTreeMap<String, u64>>,
    required_units: Option<Vec<String>>,
    reason: Option<String>,
    error: Option<String>,
}

// The `cddl` crate cannot match a map key against a `.regexp`, so units are checked as text.
#[cfg(feature = "budget")]
fn budget_conforms(rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec/budget-v1.cddl")).unwrap();
    let original = "amounts = { + unit => amount }";
    assert!(extension.contains(original));
    let extension = extension.replace(original, "amounts = { + tstr => amount }");
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(feature = "budget")]
#[test]
fn budget() {
    use cronch_protocol::budget::{self, Detail};
    use cronch_protocol::Budget;

    let text = std::fs::read_to_string(root().join("vectors/budget-v1.json")).unwrap();
    for v in serde_json::from_str::<BudgetFile>(&text).unwrap().vectors {
        let envelope = Envelope::decode(&unhex(&v.hex)).unwrap();
        let (got, rule, data) = match v.kind.as_str() {
            "call" => {
                let data = envelope.data(budget::NAMESPACE).unwrap().clone();
                let got = Budget::of(&envelope).map(|b| {
                    let b = b.unwrap();
                    assert_eq!(b.encode(), data, "re-encoded differently: {}", v.name);
                    assert_eq!(Some(b.limits()), v.limits.as_ref(), "limits: {}", v.name);
                    assert_eq!(
                        Some(b.required_units(&envelope)),
                        v.required_units
                            .iter()
                            .flatten()
                            .map(String::as_str)
                            .collect::<Vec<_>>()
                            .into(),
                        "required units: {}",
                        v.name
                    );
                });
                (got, "budget", Some(data))
            }
            "failure" => {
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                let Outcome::Failure(f) = &r.result else {
                    panic!("not a failure: {}", v.name)
                };
                let got = Detail::of(&r.result).map(|d| {
                    let d = d.unwrap();
                    assert_eq!(
                        Some(d.encode()),
                        f.detail,
                        "re-encoded differently: {}",
                        v.name
                    );
                    assert_eq!(v.reason.as_deref(), Some(f.reason.as_str()), "{}", v.name);
                });
                (got, "exhausted", f.detail.clone())
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        let matches = data
            .as_deref()
            .is_some_and(|d| cbor::decode(d).is_some() && budget_conforms(rule, d));
        match got {
            Ok(()) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                assert!(matches, "doesn't match the CDDL: {}", v.name);
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some("invalid"), "error: {}", v.name);
                // Units as map keys, the order of lists of units, and rules that relate fields
                // are beyond the CDDL here.
                let beyond_cddl = [
                    "a bare unit",
                    "a hyphenated bare unit",
                    "a unit with a capital",
                    "a currency code in capitals",
                    "a unit that is a namespace",
                    "a qualified unit with no name",
                ];
                assert_eq!(
                    matches,
                    beyond_cddl.contains(&v.name.as_str()),
                    "CDDL: {}",
                    v.name
                );
            }
        }
    }
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "execution", feature = "crypto")
))]
#[derive(Deserialize)]
struct MessageFile {
    vectors: Vec<MessageVector>,
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "execution", feature = "crypto")
))]
#[derive(Deserialize)]
struct MessageVector {
    name: String,
    kind: String,
    hex: String,
    valid: bool,
    request: Option<String>,
    request_hash: Option<String>,
    #[cfg_attr(not(feature = "reuse"), allow(dead_code))]
    identity: Option<String>,
    #[cfg_attr(not(feature = "reuse"), allow(dead_code))]
    constructions: Option<Vec<String>>,
    #[cfg_attr(not(feature = "reuse"), allow(dead_code))]
    construction: Option<String>,
    #[cfg_attr(not(feature = "reuse"), allow(dead_code))]
    goal: Option<String>,
    #[cfg_attr(not(feature = "reuse"), allow(dead_code))]
    checker: Option<String>,
    #[cfg_attr(not(feature = "reuse"), allow(dead_code))]
    receipts: Option<Vec<String>>,
    error: Option<String>,
    #[cfg_attr(not(all(feature = "execution", feature = "crypto")), allow(dead_code))]
    receiver: Option<String>,
    #[cfg_attr(not(all(feature = "execution", feature = "crypto")), allow(dead_code))]
    receipt_signed_bytes: Option<String>,
    #[cfg_attr(not(all(feature = "execution", feature = "crypto")), allow(dead_code))]
    earlier: Option<Vec<String>>,
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "exchange", feature = "crypto"),
    all(feature = "execution", feature = "crypto"),
    all(feature = "effects", feature = "crypto")
))]
fn field(value: &cbor::Value, key: &str) -> Option<cbor::Value> {
    let cbor::Value::Map(entries) = value else {
        return None;
    };
    entries
        .iter()
        .find(|(k, _)| k == key.as_bytes())
        .and_then(|(_, v)| cbor::decode(&cbor::encode(v)))
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "exchange", feature = "crypto"),
    all(feature = "execution", feature = "crypto"),
    all(feature = "effects", feature = "crypto")
))]
fn extension_part(envelope: &[u8]) -> Vec<u8> {
    let payload = field(&cbor::decode(envelope).unwrap(), "payload").unwrap();
    match field(&payload, "result") {
        Some(result) => cbor::encode(&result),
        None => cbor::encode(&payload),
    }
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "execution", feature = "crypto")
))]
fn conforms_with_core(file: &str, rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec").join(file)).unwrap();
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(feature = "reuse")]
#[test]
fn reuse() {
    use cronch_protocol::reuse::{self, Found, Lookup, Matches, Receipts};
    use cronch_protocol::Payload;

    let text = std::fs::read_to_string(root().join("vectors/reuse-v1.json")).unwrap();
    for v in serde_json::from_str::<MessageFile>(&text).unwrap().vectors {
        let bytes = unhex(&v.hex);
        let envelope = Envelope::decode(&bytes).unwrap();
        assert!(conforms("message", &bytes), "core CDDL: {}", v.name);
        let got = match v.kind.as_str() {
            "message" => reuse::check(&envelope).map_err(|_| "invalid"),
            "exchange" => {
                let request = Envelope::decode(&unhex(v.request.as_ref().unwrap())).unwrap();
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                let receipts = match &request.payload {
                    Payload::Call(c) => Receipts::of(c).unwrap().is_some(),
                    _ => false,
                };
                let got = if receipts {
                    reuse::accept_receipts(&request, r).map(|_| ())
                } else {
                    reuse::accept(&request, r).map(|_| ())
                };
                got.map_err(|_| "mismatch")
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        let part = extension_part(&bytes);
        let matches = conforms_with_core(
            "reuse-v1.cddl",
            "lookup / matches / receipts / found",
            &part,
        );
        match got {
            Ok(()) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                if v.kind != "message" {
                    continue;
                }
                assert_eq!(
                    envelope.encode(),
                    bytes,
                    "re-encoded differently: {}",
                    v.name
                );
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                assert!(matches, "doesn't match the CDDL: {}", v.name);
                let texts = |set: &std::collections::BTreeSet<cronch_protocol::Hash>| {
                    Some(set.iter().map(|h| h.to_string()).collect::<Vec<_>>())
                };
                match &envelope.payload {
                    Payload::Call(c) => match Receipts::of(c).unwrap() {
                        Some(r) => {
                            let got =
                                [r.construction, r.goal, r.checker].map(|h| Some(h.to_string()));
                            let want = [v.construction.clone(), v.goal.clone(), v.checker.clone()];
                            assert_eq!(got, want, "receipts: {}", v.name);
                        }
                        None => assert_eq!(
                            Some(Lookup::of(c).unwrap().unwrap().identity.to_string()),
                            v.identity,
                            "identity: {}",
                            v.name
                        ),
                    },
                    Payload::Response(r) => match Found::of(&r.result).unwrap() {
                        Some(f) => {
                            assert_eq!(texts(&f.receipts), v.receipts, "receipts: {}", v.name)
                        }
                        None => {
                            let list = Matches::of(&r.result).unwrap().unwrap().constructions;
                            assert_eq!(texts(&list), v.constructions, "{}", v.name);
                        }
                    },
                    Payload::Object(_) => panic!("an object: {}", v.name),
                }
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some(e), "error: {}", v.name);
                if v.kind == "message" {
                    // The order of `constructions` and `receipts`, and a hash's code, are beyond the
                    // CDDL.
                    let beyond_cddl = [
                        "matches out of order",
                        "matches with a repeat",
                        "found out of order",
                        "found with a repeat",
                        "lookup whose identity has another algorithm code",
                    ];
                    assert_eq!(
                        matches,
                        beyond_cddl.contains(&v.name.as_str()),
                        "CDDL: {}",
                        v.name
                    );
                }
            }
        }
    }
}

#[cfg(feature = "jobs")]
fn jobs_part(envelope: &Envelope, bytes: &[u8]) -> Option<(&'static str, Vec<u8>)> {
    use cronch_protocol::{jobs, Call, Outcome, Payload};
    if let Some(data) = envelope.data(jobs::NAMESPACE) {
        return Some(("jobs", data.clone()));
    }
    let ours = match &envelope.payload {
        Payload::Call(Call::Extension(e)) => e.namespace() == jobs::NAMESPACE,
        Payload::Response(r) => {
            matches!(&r.result, Outcome::Extension(e) if e.namespace() == jobs::NAMESPACE)
        }
        _ => false,
    };
    ours.then(|| ("job / poll / cancel / status", extension_part(bytes)))
}

#[cfg(feature = "jobs")]
#[test]
fn jobs() {
    use cronch_protocol::{jobs, Payload};

    let text = std::fs::read_to_string(root().join("vectors/jobs-v1.json")).unwrap();
    for v in serde_json::from_str::<MessageFile>(&text).unwrap().vectors {
        let bytes = unhex(&v.hex);
        let envelope = Envelope::decode(&bytes).unwrap();
        assert!(conforms("message", &bytes), "core CDDL: {}", v.name);
        let got = match v.kind.as_str() {
            "message" => jobs::check(&envelope).map_err(|_| "invalid"),
            "exchange" => {
                let request = Envelope::decode(&unhex(v.request.as_ref().unwrap())).unwrap();
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                jobs::accept(&request, r)
                    .map(|_| ())
                    .map_err(|_| "mismatch")
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        let part = jobs_part(&envelope, &bytes);
        let matches = part.as_ref().map(|(rule, data)| {
            cbor::decode(data).is_some() && conforms_with_core("jobs-v1.cddl", rule, data)
        });
        match got {
            Ok(()) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                if v.kind != "message" {
                    continue;
                }
                assert_eq!(
                    envelope.encode(),
                    bytes,
                    "re-encoded differently: {}",
                    v.name
                );
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                assert_ne!(matches, Some(false), "doesn't match the CDDL: {}", v.name);
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some(e), "error: {}", v.name);
                if v.kind == "message" {
                    // The CDDL takes a failure's detail from the core, which allows one here.
                    let beyond_cddl = ["an unknown job, with a detail"];
                    let expected = beyond_cddl.contains(&v.name.as_str());
                    assert_eq!(matches.unwrap_or(true), expected, "CDDL: {}", v.name);
                }
            }
        }
    }
}

#[cfg(all(feature = "execution", feature = "crypto"))]
#[test]
fn execution() {
    use cronch_protocol::execution::{self, Discard, Receipt};
    use cronch_protocol::{signed, Hash, Key, Payload};

    let text = std::fs::read_to_string(root().join("vectors/execution-v1.json")).unwrap();
    for v in serde_json::from_str::<MessageFile>(&text).unwrap().vectors {
        let bytes = unhex(&v.hex);
        let envelope = Envelope::decode(&bytes).unwrap();
        assert!(conforms("message", &bytes), "core CDDL: {}", v.name);
        let got = match v.kind.as_str() {
            "message" => execution::check(&envelope).map_err(|_| "invalid"),
            "exchange" => {
                let request = Envelope::decode(&unhex(v.request.as_ref().unwrap())).unwrap();
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                let earlier: Vec<Hash> = v
                    .earlier
                    .iter()
                    .flatten()
                    .map(|h| h.parse().unwrap())
                    .collect();
                execution::accept(&request, r, &earlier)
                    .map(|_| ())
                    .map_err(|e| match e {
                        Discard::OtherRequest => "request",
                        Discard::BadSignature => "signature",
                        _ => "mismatch",
                    })
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        let ours = matches!(
            &envelope.payload,
            Payload::Call(cronch_protocol::Call::Extension(_))
        ) || matches!(&envelope.payload, Payload::Response(r) if matches!(r.result, cronch_protocol::Outcome::Extension(_)));
        let part = extension_part(&bytes);
        let matches = ours && conforms_with_core("execution-v1.cddl", "perform / receipt", &part);
        match got {
            Ok(()) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                if v.kind != "message" {
                    continue;
                }
                assert_eq!(
                    envelope.encode(),
                    bytes,
                    "re-encoded differently: {}",
                    v.name
                );
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                assert_eq!(matches, ours, "doesn't match the CDDL: {}", v.name);
                if let Some(receiver) = &v.receiver {
                    let receiver: Key = receiver.parse().unwrap();
                    assert!(
                        signed::verify(&envelope, &[receiver]).unwrap().is_some(),
                        "{}",
                        v.name
                    );
                }
                if let Payload::Response(r) = &envelope.payload {
                    if let Some(receipt) = Receipt::of(&r.result).unwrap() {
                        assert!(execution::verify_receipt(&receipt), "signature: {}", v.name);
                        assert_eq!(
                            Some(hex(&receipt.signed_bytes())),
                            v.receipt_signed_bytes,
                            "signed bytes: {}",
                            v.name
                        );
                    }
                }
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some(e), "error: {}", v.name);
                if v.kind == "message" {
                    // A perform's `required` is beyond the CDDL, and the `cddl` crate does not
                    // apply `.ne` to a byte string.
                    let beyond_cddl = [
                        "a perform whose signature is not required",
                        "an unsigned perform",
                        "a receipt with an empty attestation",
                    ];
                    assert_eq!(
                        matches,
                        beyond_cddl.contains(&v.name.as_str()),
                        "CDDL: {}",
                        v.name
                    );
                }
            }
        }
    }
}

#[cfg(feature = "lean4")]
fn lean4_translation(
    file: &str,
    with: &std::collections::BTreeMap<
        cronch_protocol::lean4::Name,
        cronch_protocol::lean4::kernel::Ref,
    >,
) -> (
    cronch_protocol::Hash,
    cronch_protocol::lean4::translate::Translation,
) {
    use cronch_protocol::lean4::translate;
    let text = std::fs::read_to_string(root().join("vectors").join(file)).unwrap();
    let x = translate::Export::parse(&text).unwrap();
    let (l, t) = translate::translate_language(&x, with).unwrap();
    (Object::Language(l).content_hash(), t)
}

#[cfg(feature = "lean4")]
fn lean4_ref(r: &cronch_protocol::lean4::kernel::Ref) -> serde_json::Value {
    use cronch_protocol::lean4::kernel::Ref;
    match r {
        Ref::Def(h) => serde_json::json!(["def", h.to_string()]),
        Ref::Member(h, i) => serde_json::json!(["member", h.to_string(), i]),
        Ref::Own(i) => serde_json::json!(["self", i]),
        Ref::Goal(g) => serde_json::json!(["goal", g.to_string()]),
        Ref::Value(c, g) => serde_json::json!(["value", c.to_string(), g.to_string()]),
    }
}

#[cfg(feature = "lean4")]
fn lean4_dotted(n: &cronch_protocol::lean4::Name) -> String {
    use cronch_protocol::lean4::NamePart;
    n.iter()
        .map(|p| match p {
            NamePart::Str(s) => s.clone(),
            NamePart::Num(i) => i.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// The hex SHA-256 of an export's bytes, as `lean4.json` gives it.
#[cfg(feature = "lean4")]
fn export_sha256(export: &str) -> String {
    use sha2::{Digest, Sha256};
    Sha256::digest(export.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The tables of spec/languages/lean4-facts.md's appendices are those of the crate.
#[cfg(feature = "lean4")]
#[test]
fn lean4_facts_tables() {
    use cronch_protocol::lean4::{builtins::LATER, fields::Holds, fields::FIELDS};
    let spec = std::fs::read_to_string(root().join("spec/languages/lean4-facts.md")).unwrap();
    let (_, spec) = spec.split_once("## Appendix A.").unwrap();
    let (fields, built_ins) = spec.split_once("## Appendix B.").unwrap();
    let rows = |text: &str| -> Vec<Vec<String>> {
        text.lines()
            .filter(|l| l.starts_with("| `"))
            .map(|l| {
                l.trim_matches('|')
                    .split('|')
                    .map(|c| c.trim().replace('`', ""))
                    .collect()
            })
            .collect()
    };
    let holds = |h: &Holds| match h {
        Holds::Other => None,
        h => Some(format!("{h:?}")),
    };
    let known: Vec<_> = FIELDS
        .iter()
        .map(|(f, h)| (f.to_string(), holds(h)))
        .collect();
    let stated: Vec<_> = rows(fields)
        .into_iter()
        .map(|r| {
            (
                r[0].clone(),
                Some(r[1].clone()).filter(|k| k != "Bool" && k != "Other"),
            )
        })
        .collect();
    assert_eq!(known, stated);
    let known: Vec<_> = LATER
        .iter()
        .map(|(since, n, role)| vec![n.to_string(), role.as_str().into(), format!("3.{since}.0")])
        .collect();
    assert_eq!(known, rows(built_ins));
}

#[cfg(feature = "lean4")]
#[test]
fn lean4() {
    use cronch_protocol::lean4;
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct LeanFile {
        vectors: Vec<LeanVector>,
        compositions: Vec<LeanComposition>,
        definitions: Vec<LeanDefinition>,
        translations: Vec<LeanTranslation>,
        exports: Vec<LeanExport>,
    }

    #[derive(Deserialize)]
    struct LeanExport {
        name: String,
        export: String,
        with: String,
        refused: bool,
        #[serde(default)]
        fields: BTreeMap<String, String>,
        refs: Option<BTreeMap<String, serde_json::Value>>,
        untranslated: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct LeanDefinition {
        name: String,
        definition: String,
        objects: Vec<String>,
        translations: Vec<String>,
        release: String,
        commit: String,
        format: Option<String>,
        language: String,
        export_sha256: Option<String>,
        axioms: Option<Vec<String>>,
        open: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct LeanVector {
        name: String,
        goal: Option<String>,
        construction: Option<String>,
        definition: Option<String>,
        valid: bool,
    }

    #[derive(Deserialize)]
    struct LeanComposition {
        name: String,
        goal: String,
        construction: String,
        objects: Vec<String>,
        translations: Vec<String>,
        filling: BTreeMap<String, String>,
        module: Option<String>,
        open: Option<Vec<String>>,
        release: Option<String>,
        commit: Option<String>,
        format: Option<String>,
        language: Option<String>,
        export_sha256: Option<String>,
        axioms: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct LeanTranslation {
        export: String,
        with: Option<String>,
        language: String,
        objects: Vec<String>,
        refs: BTreeMap<String, serde_json::Value>,
        untranslated: Vec<String>,
    }

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(conforms("object", &bytes), "core CDDL: {hex}");
        Object::decode(&bytes).unwrap_or_else(|e| panic!("{e:?}: {hex}"))
    };
    let text = std::fs::read_to_string(root().join("vectors/lean4.json")).unwrap();
    let file = serde_json::from_str::<LeanFile>(&text).unwrap();
    for v in file.vectors {
        if let Some(d) = &v.definition {
            let Object::Definition(d) = object(d) else {
                panic!("not a definition: {}", v.name)
            };
            assert_eq!(lean4::check_definition(&d).is_ok(), v.valid, "{}", v.name);
            continue;
        }
        let Object::Goal(goal) = object(v.goal.as_ref().unwrap()) else {
            panic!("not a goal: {}", v.name)
        };
        let Some(c) = &v.construction else {
            assert_eq!(lean4::check_goal(&goal).is_ok(), v.valid, "{}", v.name);
            continue;
        };
        let Object::Construction(c) = object(c) else {
            panic!("not a construction: {}", v.name)
        };
        assert_eq!(
            lean4::check_construction(&c, &goal).is_ok(),
            v.valid,
            "{}",
            v.name
        );
    }

    let mut pool: BTreeMap<String, lean4::translate::Translation> = BTreeMap::new();
    // The built-ins first: the others are translated with their summaries.
    let (first, rest): (Vec<_>, Vec<_>) = file.translations.iter().partition(|t| t.with.is_none());
    for t in first.into_iter().chain(rest) {
        let with = t
            .with
            .as_ref()
            .map_or_else(BTreeMap::new, |w| pool[w].refs.clone());
        let (language, made) = lean4_translation(&t.export, &with);
        assert_eq!(language.to_string(), t.language, "language: {}", t.export);
        let hashes: Vec<String> = made.objects.keys().map(|h| h.to_string()).collect();
        assert_eq!(hashes, t.objects, "objects: {}", t.export);
        let refs: BTreeMap<String, serde_json::Value> = made
            .refs
            .iter()
            .map(|(n, r)| (lean4_dotted(n), lean4_ref(r)))
            .collect();
        assert_eq!(refs, t.refs, "refs: {}", t.export);
        let untranslated: Vec<String> = made.untranslated.iter().map(lean4_dotted).collect();
        assert_eq!(untranslated, t.untranslated, "untranslated: {}", t.export);
        pool.insert(t.export.clone(), made);
    }
    for e in &file.exports {
        let fields = e.fields.iter().map(|(f, holds)| {
            let holds = match holds.as_str() {
                "Nat" => lean4::fields::Holds::Nat,
                "Name" => lean4::fields::Holds::Name,
                "Level" => lean4::fields::Holds::Level,
                _ => lean4::fields::Holds::Expr,
            };
            (f.clone(), holds)
        });
        let made = lean4::translate::Export::parse_with(&e.export, fields.collect())
            .and_then(|x| lean4::translate::translate_language(&x, &pool[&e.with].refs));
        assert_eq!(made.is_err(), e.refused, "export: {}", e.name);
        if let (Some(refs), Ok((_, made))) = (&e.refs, made) {
            let found: BTreeMap<String, serde_json::Value> = made
                .refs
                .iter()
                .map(|(n, r)| (lean4_dotted(n), lean4_ref(r)))
                .collect();
            assert_eq!(&found, refs, "refs: {}", e.name);
            let found: Vec<String> = made.untranslated.iter().map(lean4_dotted).collect();
            assert_eq!(Some(found), e.untranslated, "untranslated: {}", e.name);
        }
    }
    // Each release's language has the table of its built-ins' references.
    for t in file.translations.iter().filter(|t| t.with.is_none()) {
        let made = &pool[&t.export];
        let table = lean4::table_in(&made.objects, &t.language.parse().unwrap()).unwrap();
        let first = made.objects.get(&t.language.parse().unwrap());
        let Some(Object::Language(l)) = first else {
            panic!("no language: {}", t.export)
        };
        let format = match lean4::Family::of(l).unwrap() {
            lean4::Family::Fixed => "3.1.0",
            lean4::Family::Facts => "3.2.0",
        };
        assert_eq!(table.len(), lean4::builtins::names(format).len());
        for b in &table {
            let name: lean4::Name = b
                .name
                .split('.')
                .map(|p| lean4::NamePart::Str(p.into()))
                .collect();
            assert_eq!(made.refs.get(&name), Some(&b.reference), "{}", b.name);
        }
    }

    for v in file.compositions {
        let Object::Goal(goal) = object(&v.goal) else {
            panic!("not a goal: {}", v.name)
        };
        let Object::Construction(c) = object(&v.construction) else {
            panic!("not a construction: {}", v.name)
        };
        let mut objects: BTreeMap<Hash, Object> = BTreeMap::new();
        for t in &v.translations {
            objects.extend(pool[t].objects.clone());
        }
        for o in v.objects.iter().map(|hex| object(hex)) {
            objects.insert(o.content_hash(), o);
        }
        let filling: BTreeMap<Hash, Hash> = v
            .filling
            .iter()
            .map(|(g, c)| (g.parse().unwrap(), c.parse().unwrap()))
            .collect();
        let open = |o: &BTreeSet<Hash>| o.iter().map(|h| h.to_string()).collect::<Vec<_>>();
        let Some(release) = v.release else {
            let composed =
                lean4::source::module_with_open_goals(&c, &goal, &objects, &filling).ok();
            assert_eq!(
                composed.as_ref().map(|m| m.formed.clone()),
                v.module,
                "module: {}",
                v.name
            );
            assert_eq!(
                composed.as_ref().map(|m| open(&m.open)),
                v.open,
                "open: {}",
                v.name
            );
            let complete = composed.and_then(|m| m.complete().ok());
            assert_eq!(
                lean4::source::module(&c, &goal, &objects, &filling).ok(),
                complete,
                "{}",
                v.name
            );
            continue;
        };
        let release = lean4::Release {
            format: v.format.clone().unwrap_or("3.1.0".into()),
            name: release,
            commit: v.commit.clone().unwrap(),
        };
        let language: Hash = v.language.as_ref().unwrap().parse().unwrap();
        let export =
            lean4::export_with_open_goals(&c, &goal, &objects, &filling, &release, &language).ok();
        assert_eq!(
            export.as_ref().map(|e| export_sha256(&e.formed)),
            v.export_sha256,
            "export: {}",
            v.name
        );
        assert_eq!(
            export.as_ref().map(|e| open(&e.open)),
            v.open,
            "open: {}",
            v.name
        );
        let complete = export.clone().and_then(|e| e.complete().ok());
        assert_eq!(
            lean4::export(&c, &goal, &objects, &filling, &release, &language).ok(),
            complete,
            "{}",
            v.name
        );
        if let Some(e) = export {
            let axioms =
                lean4::axioms_with_open_goals(&c, &goal, &objects, &filling, &language).unwrap();
            let found: Vec<String> = axioms.formed.iter().map(|h| h.to_string()).collect();
            assert_eq!(Some(found), v.axioms, "axioms: {}", v.name);
            assert_eq!(axioms.open, e.open, "{}", v.name);
            assert_eq!(
                lean4::axioms(&c, &goal, &objects, &filling, &language).is_ok(),
                e.open.is_empty(),
                "{}",
                v.name
            );
        }
    }
    for v in file.definitions {
        let d: Hash = v.definition.parse().unwrap();
        let mut objects: BTreeMap<Hash, Object> = BTreeMap::new();
        for t in &v.translations {
            objects.extend(pool[t].objects.clone());
        }
        for o in v.objects.iter().map(|hex| object(hex)) {
            objects.insert(o.content_hash(), o);
        }
        let release = lean4::Release {
            format: v.format.clone().unwrap_or("3.1.0".into()),
            name: v.release.clone(),
            commit: v.commit.clone(),
        };
        let language: Hash = v.language.parse().unwrap();
        let export = lean4::export_definition(&d, &objects, &release, &language).ok();
        assert_eq!(
            export.as_ref().map(|e| export_sha256(&e.formed)),
            v.export_sha256,
            "export: {}",
            v.name
        );
        if let Some(e) = export {
            let axioms = lean4::definition_axioms(&d, &objects, &language).unwrap();
            let found: Vec<String> = axioms.formed.iter().map(|h| h.to_string()).collect();
            assert_eq!(Some(found), v.axioms, "axioms: {}", v.name);
            let open: Vec<String> = e.open.iter().map(|h| h.to_string()).collect();
            assert_eq!(Some(open), v.open, "open: {}", v.name);
            assert_eq!(axioms.open, e.open, "{}", v.name);
        }
    }

    lean4_programs(&serde_json::from_str::<serde_json::Value>(&text).unwrap());
}

#[cfg(feature = "rocq")]
#[test]
fn rocq() {
    use cronch_protocol::rocq;
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct RocqFile {
        language: String,
        language_hash: String,
        vectors: Vec<RocqVector>,
    }

    #[derive(Deserialize)]
    struct RocqVector {
        name: String,
        goal: Option<String>,
        definition: Option<String>,
        construction: Option<String>,
        valid: bool,
        objects: Option<Vec<String>>,
        filling: Option<BTreeMap<String, String>>,
        files: Option<Vec<RocqFileOut>>,
        open: Option<Vec<String>>,
    }

    #[derive(Deserialize, Debug, PartialEq)]
    struct RocqFileOut {
        path: String,
        contents: String,
    }
    let out = |files: Vec<(String, String)>| {
        files
            .into_iter()
            .map(|(path, contents)| RocqFileOut { path, contents })
            .collect::<Vec<_>>()
    };

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(conforms("object", &bytes), "core CDDL: {hex}");
        Object::decode(&bytes).unwrap()
    };
    let text = std::fs::read_to_string(root().join("vectors/rocq.json")).unwrap();
    let file = serde_json::from_str::<RocqFile>(&text).unwrap();
    let Object::Language(language) = object(&file.language) else {
        panic!("not a language")
    };
    assert_eq!(language, rocq::language());
    assert_eq!(language.content_hash().to_string(), file.language_hash);
    assert_eq!(rocq::language_hash(), language.content_hash());
    let vectors = file.vectors;
    assert!(vectors.iter().any(|v| v.files.is_some()));
    for v in vectors {
        if let Some(d) = &v.definition {
            let Object::Definition(d) = object(d) else {
                panic!("not a definition: {}", v.name)
            };
            assert_eq!(rocq::check_definition(&d).is_ok(), v.valid, "{}", v.name);
            if let Some(cited) = &v.objects {
                let objects: BTreeMap<Hash, Object> = cited
                    .iter()
                    .map(|hex| object(hex))
                    .map(|o| (o.content_hash(), o))
                    .collect();
                assert_eq!(
                    rocq::definition_files(&d, &objects).ok().map(out),
                    v.files,
                    "module: {}",
                    v.name
                );
            }
            continue;
        }
        let Object::Goal(goal) = object(v.goal.as_deref().unwrap()) else {
            panic!("not a goal: {}", v.name)
        };
        let Some(c) = &v.construction else {
            assert_eq!(rocq::check_goal(&goal).is_ok(), v.valid, "{}", v.name);
            continue;
        };
        let Object::Construction(c) = object(c) else {
            panic!("not a construction: {}", v.name)
        };
        assert_eq!(rocq::check_construction(&c).is_ok(), v.valid, "{}", v.name);
        if !v.valid {
            continue;
        }
        let objects: BTreeMap<Hash, Object> = v
            .objects
            .unwrap()
            .iter()
            .map(|hex| object(hex))
            .map(|o| (o.content_hash(), o))
            .collect();
        let filling = v
            .filling
            .unwrap()
            .iter()
            .map(|(g, c)| (g.parse().unwrap(), c.parse().unwrap()))
            .collect();
        let composed = rocq::files_with_open_goals(&c, &goal, &objects, &filling).ok();
        assert_eq!(
            composed.as_ref().map(|m| out(m.formed.clone())),
            v.files,
            "files: {}",
            v.name
        );
        let open = composed
            .as_ref()
            .map(|m| m.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        assert_eq!(open, v.open, "open: {}", v.name);
        let complete = composed.and_then(|m| m.complete().ok());
        assert_eq!(
            rocq::files(&c, &goal, &objects, &filling).ok(),
            complete,
            "{}",
            v.name
        );
    }
}

#[cfg(feature = "verus")]
#[test]
fn verus() {
    use cronch_protocol::verus;
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct VerusFile {
        language: String,
        language_hash: String,
        vectors: Vec<VerusVector>,
    }

    #[derive(Deserialize)]
    struct VerusVector {
        name: String,
        goal: Option<String>,
        definition: Option<String>,
        construction: Option<String>,
        valid: bool,
        objects: Option<Vec<String>>,
        filling: Option<BTreeMap<String, String>>,
        module: Option<String>,
        open: Option<Vec<String>>,
    }

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(conforms("object", &bytes), "core CDDL: {hex}");
        Object::decode(&bytes).unwrap()
    };
    let text = std::fs::read_to_string(root().join("vectors/verus.json")).unwrap();
    let file = serde_json::from_str::<VerusFile>(&text).unwrap();
    let Object::Language(language) = object(&file.language) else {
        panic!("not a language")
    };
    assert_eq!(language, verus::language());
    assert_eq!(language.content_hash().to_string(), file.language_hash);
    assert_eq!(verus::language_hash(), language.content_hash());
    let vectors = file.vectors;
    assert!(vectors.iter().any(|v| v.module.is_some()));
    for v in vectors {
        if let Some(d) = &v.definition {
            let Object::Definition(d) = object(d) else {
                panic!("not a definition: {}", v.name)
            };
            assert_eq!(verus::check_definition(&d).is_ok(), v.valid, "{}", v.name);
            if let Some(cited) = &v.objects {
                let objects: BTreeMap<Hash, Object> = cited
                    .iter()
                    .map(|hex| object(hex))
                    .map(|o| (o.content_hash(), o))
                    .collect();
                assert_eq!(
                    verus::definition_module(&d, &objects).ok(),
                    v.module,
                    "module: {}",
                    v.name
                );
            }
            continue;
        }
        let Object::Goal(goal) = object(v.goal.as_deref().unwrap()) else {
            panic!("not a goal: {}", v.name)
        };
        let Some(c) = &v.construction else {
            assert_eq!(verus::check_goal(&goal).is_ok(), v.valid, "{}", v.name);
            continue;
        };
        let Object::Construction(c) = object(c) else {
            panic!("not a construction: {}", v.name)
        };
        assert_eq!(verus::check_construction(&c).is_ok(), v.valid, "{}", v.name);
        if !v.valid {
            continue;
        }
        let objects: BTreeMap<Hash, Object> = v
            .objects
            .unwrap()
            .iter()
            .map(|hex| object(hex))
            .map(|o| (o.content_hash(), o))
            .collect();
        let filling = v
            .filling
            .unwrap()
            .iter()
            .map(|(g, c)| (g.parse().unwrap(), c.parse().unwrap()))
            .collect();
        let composed = verus::module_with_open_goals(&c, &goal, &objects, &filling).ok();
        assert_eq!(
            composed.as_ref().map(|m| m.formed.clone()),
            v.module,
            "module: {}",
            v.name
        );
        let open = composed
            .as_ref()
            .map(|m| m.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        assert_eq!(open, v.open, "open: {}", v.name);
        let complete = composed.and_then(|m| m.complete().ok());
        assert_eq!(
            verus::module(&c, &goal, &objects, &filling).ok(),
            complete,
            "{}",
            v.name
        );
    }
}

#[cfg(feature = "dafny")]
#[test]
fn dafny() {
    use cronch_protocol::dafny;
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct DafnyFile {
        language: String,
        language_hash: String,
        vectors: Vec<DafnyVector>,
    }

    #[derive(Deserialize)]
    struct DafnyVector {
        name: String,
        goal: Option<String>,
        definition: Option<String>,
        construction: Option<String>,
        valid: bool,
        objects: Option<Vec<String>>,
        filling: Option<BTreeMap<String, String>>,
        module: Option<String>,
        open: Option<Vec<String>>,
    }

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(conforms("object", &bytes), "core CDDL: {hex}");
        Object::decode(&bytes).unwrap()
    };
    let text = std::fs::read_to_string(root().join("vectors/dafny.json")).unwrap();
    let file = serde_json::from_str::<DafnyFile>(&text).unwrap();
    let Object::Language(language) = object(&file.language) else {
        panic!("not a language")
    };
    assert_eq!(language, dafny::language());
    assert_eq!(language.content_hash().to_string(), file.language_hash);
    assert_eq!(dafny::language_hash(), language.content_hash());
    let vectors = file.vectors;
    assert!(vectors.iter().any(|v| v.module.is_some()));
    for v in vectors {
        if let Some(d) = &v.definition {
            let Object::Definition(d) = object(d) else {
                panic!("not a definition: {}", v.name)
            };
            assert_eq!(dafny::check_definition(&d).is_ok(), v.valid, "{}", v.name);
            if let Some(cited) = &v.objects {
                let objects: BTreeMap<Hash, Object> = cited
                    .iter()
                    .map(|hex| object(hex))
                    .map(|o| (o.content_hash(), o))
                    .collect();
                assert_eq!(
                    dafny::definition_module(&d, &objects).ok(),
                    v.module,
                    "module: {}",
                    v.name
                );
            }
            continue;
        }
        let Object::Goal(goal) = object(v.goal.as_deref().unwrap()) else {
            panic!("not a goal: {}", v.name)
        };
        let Some(c) = &v.construction else {
            assert_eq!(dafny::check_goal(&goal).is_ok(), v.valid, "{}", v.name);
            continue;
        };
        let Object::Construction(c) = object(c) else {
            panic!("not a construction: {}", v.name)
        };
        assert_eq!(dafny::check_construction(&c).is_ok(), v.valid, "{}", v.name);
        if !v.valid {
            continue;
        }
        let objects: BTreeMap<Hash, Object> = v
            .objects
            .unwrap()
            .iter()
            .map(|hex| object(hex))
            .map(|o| (o.content_hash(), o))
            .collect();
        let filling = v
            .filling
            .unwrap()
            .iter()
            .map(|(g, c)| (g.parse().unwrap(), c.parse().unwrap()))
            .collect();
        let composed = dafny::module_with_open_goals(&c, &goal, &objects, &filling).ok();
        assert_eq!(
            composed.as_ref().map(|m| m.formed.clone()),
            v.module,
            "module: {}",
            v.name
        );
        let open = composed
            .as_ref()
            .map(|m| m.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        assert_eq!(open, v.open, "open: {}", v.name);
        let complete = composed.and_then(|m| m.complete().ok());
        assert_eq!(
            dafny::module(&c, &goal, &objects, &filling).ok(),
            complete,
            "{}",
            v.name
        );
    }
}

#[cfg(feature = "bend2")]
#[test]
fn bend2() {
    use cronch_protocol::bend2;
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct Bend2File {
        language: String,
        language_hash: String,
        vectors: Vec<Bend2Vector>,
    }

    #[derive(Deserialize)]
    struct Bend2Vector {
        name: String,
        goal: Option<String>,
        definition: Option<String>,
        construction: Option<String>,
        valid: bool,
        objects: Option<Vec<String>>,
        filling: Option<BTreeMap<String, String>>,
        module: Option<String>,
        open: Option<Vec<String>>,
    }

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(conforms("object", &bytes), "core CDDL: {hex}");
        Object::decode(&bytes).unwrap()
    };
    let text = std::fs::read_to_string(root().join("vectors/bend2.json")).unwrap();
    let file = serde_json::from_str::<Bend2File>(&text).unwrap();
    let Object::Language(language) = object(&file.language) else {
        panic!("not a language")
    };
    assert_eq!(language, bend2::language());
    assert_eq!(language.content_hash().to_string(), file.language_hash);
    assert_eq!(bend2::language_hash(), language.content_hash());
    let vectors = file.vectors;
    assert!(vectors.iter().any(|v| v.module.is_some()));
    for v in vectors {
        if let Some(d) = &v.definition {
            let Object::Definition(d) = object(d) else {
                panic!("not a definition: {}", v.name)
            };
            assert_eq!(bend2::check_definition(&d).is_ok(), v.valid, "{}", v.name);
            if let Some(cited) = &v.objects {
                let objects: BTreeMap<Hash, Object> = cited
                    .iter()
                    .map(|hex| object(hex))
                    .map(|o| (o.content_hash(), o))
                    .collect();
                assert_eq!(
                    bend2::definition_module(&d, &objects).ok(),
                    v.module,
                    "module: {}",
                    v.name
                );
            }
            continue;
        }
        let Object::Goal(goal) = object(v.goal.as_deref().unwrap()) else {
            panic!("not a goal: {}", v.name)
        };
        let Some(c) = &v.construction else {
            assert_eq!(bend2::check_goal(&goal).is_ok(), v.valid, "{}", v.name);
            continue;
        };
        let Object::Construction(c) = object(c) else {
            panic!("not a construction: {}", v.name)
        };
        assert_eq!(bend2::check_construction(&c).is_ok(), v.valid, "{}", v.name);
        if !v.valid {
            continue;
        }
        let objects: BTreeMap<Hash, Object> = v
            .objects
            .unwrap()
            .iter()
            .map(|hex| object(hex))
            .map(|o| (o.content_hash(), o))
            .collect();
        let filling = v
            .filling
            .unwrap()
            .iter()
            .map(|(g, c)| (g.parse().unwrap(), c.parse().unwrap()))
            .collect();
        let composed = bend2::module_with_open_goals(&c, &goal, &objects, &filling).ok();
        assert_eq!(
            composed.as_ref().map(|m| m.formed.clone()),
            v.module,
            "module: {}",
            v.name
        );
        let open = composed
            .as_ref()
            .map(|m| m.open.iter().map(|h| h.to_string()).collect::<Vec<_>>());
        assert_eq!(open, v.open, "open: {}", v.name);
        let complete = composed.and_then(|m| m.complete().ok());
        assert_eq!(
            bend2::module(&c, &goal, &objects, &filling).ok(),
            complete,
            "{}",
            v.name
        );
    }
}

#[cfg(feature = "http")]
#[derive(Deserialize)]
struct DescriptorFile {
    vectors: Vec<DescriptorVector>,
}

#[cfg(feature = "http")]
#[derive(Deserialize)]
struct DescriptorVector {
    name: String,
    hex: String,
    valid: bool,
    endpoint: Option<String>,
    versions: Option<BTreeSet<u64>>,
    extensions: Option<BTreeSet<String>>,
    languages: Option<BTreeSet<String>>,
    keys: Option<BTreeSet<String>>,
    max_message_bytes: Option<u64>,
    logs: Option<BTreeSet<String>>,
    error: Option<String>,
}

#[cfg(feature = "http")]
fn descriptor_conforms(bytes: &[u8]) -> bool {
    let read = |file: &str| std::fs::read_to_string(root().join("spec").join(file)).unwrap();
    let spec = format!(
        "{}\n{}\n{}",
        cddl("descriptor"),
        read("signed-v1.cddl"),
        read("transports/http.cddl")
    );
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(feature = "http")]
#[test]
fn http_descriptors() {
    use cronch_protocol::http::Descriptor;

    let text = std::fs::read_to_string(root().join("vectors/http.json")).unwrap();
    let vectors = serde_json::from_str::<DescriptorFile>(&text)
        .unwrap()
        .vectors;
    assert!(!vectors.is_empty());
    for v in vectors {
        let bytes = unhex(&v.hex);
        let decoded = Descriptor::decode(&bytes);
        if !v.valid {
            assert!(decoded.is_err(), "accepted: {}", v.name);
            assert_eq!(v.error.as_deref(), Some("invalid"), "{}", v.name);
            continue;
        }
        let d = decoded.unwrap_or_else(|e| panic!("{}: {e}", v.name));
        assert_eq!(d.encode(), bytes, "{}", v.name);
        assert!(descriptor_conforms(&bytes), "{}: CDDL", v.name);
        assert_eq!(Some(d.endpoint()), v.endpoint.as_deref(), "{}", v.name);
        assert_eq!(Some(d.versions()), v.versions.as_ref(), "{}", v.name);
        assert_eq!(Some(d.extensions()), v.extensions.as_ref(), "{}", v.name);
        let languages: BTreeSet<String> = d.languages().iter().map(|h| h.to_string()).collect();
        assert_eq!(Some(&languages), v.languages.as_ref(), "{}", v.name);
        let keys: BTreeSet<String> = d.keys().iter().map(|k| k.to_string()).collect();
        assert_eq!(Some(&keys), v.keys.as_ref(), "{}", v.name);
        assert_eq!(
            Some(d.max_message_bytes()),
            v.max_message_bytes,
            "{}",
            v.name
        );
        let logs: BTreeSet<String> = d.logs().iter().map(|h| h.to_string()).collect();
        assert_eq!(Some(&logs), v.logs.as_ref(), "{}", v.name);
    }
}

/// Programs: the uses that a runner reads from each goal, and the goal of each step.
#[cfg(feature = "lean4")]
fn lean4_programs(file: &serde_json::Value) {
    use cronch_protocol::lean4::kernel::Ref;
    use cronch_protocol::lean4::programs::{self, Action, Library, Uses};
    use cronch_protocol::{cbor, Hash};
    let programs = &file["programs"];
    let hash = |v: &serde_json::Value| v.as_str().unwrap().parse::<Hash>().unwrap();
    let reference = |n: &str| {
        let r = programs["library"].get(n)?;
        Some(match r[0].as_str().unwrap() {
            "def" => Ref::Def(hash(&r[1])),
            "member" => Ref::Member(hash(&r[1]), r[2].as_u64().unwrap()),
            _ => panic!("{n}"),
        })
    };
    let library = Library::new(
        cronch_protocol::lean4::Family::Fixed,
        hash(&file["languages"]["4.35.0"]),
        reference,
    )
    .unwrap();
    let data = |v: &serde_json::Value| cbor::decode(&unhex(v.as_str().unwrap())).unwrap();
    let goal = |v: &serde_json::Value| match Object::decode(&unhex(v.as_str().unwrap())).unwrap() {
        Object::Goal(g) => g,
        _ => panic!("not a goal"),
    };
    for v in programs["goals"].as_array().unwrap() {
        let g = goal(&v["goal"]);
        assert_eq!(g.content_hash(), hash(&v["goal_hash"]), "{}", v["name"]);
        let expected: Option<Uses> = serde_json::from_value(v["uses"].clone()).unwrap();
        assert_eq!(programs::uses(&g, &library).ok(), expected, "{}", v["name"]);
    }
    for v in programs["steps"].as_array().unwrap() {
        let Object::Construction(m) =
            Object::decode(&unhex(v["machine"].as_str().unwrap())).unwrap()
        else {
            panic!("not a construction")
        };
        let m = cronch_protocol::lean4::kernel::Kernel::from_value(&m.term).unwrap();
        let a = &v["action"];
        let action = match a.get("halt") {
            Some(r) => Action::Halt(data(r)),
            None => Action::Request {
                signature: a["request"][0].as_str().unwrap().into(),
                operation: a["request"][1].as_str().unwrap().into(),
                args: data(&a["request"][2]),
            },
        };
        let responses: Vec<_> = v["responses"]
            .as_array()
            .unwrap()
            .iter()
            .map(data)
            .collect();
        let g = programs::step_goal(&m, &data(&v["input"]), &responses, &action, &library).unwrap();
        assert_eq!(g, goal(&v["goal"]), "{}", v["name"]);
        let composition = file["compositions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == v["name"])
            .unwrap();
        assert_eq!(
            Object::Construction(programs::step_construction(&action, &library).unwrap()).encode(),
            unhex(composition["construction"].as_str().unwrap()),
            "{}",
            v["name"]
        );
    }
    for v in programs["machines"].as_array().unwrap() {
        let Object::Construction(c) =
            Object::decode(&unhex(v["program"].as_str().unwrap())).unwrap()
        else {
            panic!("not a construction")
        };
        let expected = v["machine"].as_str().map(unhex);
        let got = programs::machine(&c, &library).ok().map(|m| {
            Object::Construction(cronch_protocol::Construction { term: m.to_value() }).encode()
        });
        assert_eq!(got, expected, "{}", v["name"]);
    }
    for v in programs["splits"].as_array().unwrap() {
        let Object::Construction(m) =
            Object::decode(&unhex(v["machine"].as_str().unwrap())).unwrap()
        else {
            panic!("not a construction")
        };
        let m = cronch_protocol::lean4::kernel::Kernel::from_value(&m.term).unwrap();
        let g = goal(&v["goal"]);
        let obligation = programs::obligation(&g, &m, &library).ok();
        let sketch = programs::sketch(&g, &m, &library).ok();
        assert_eq!(
            obligation.map(|o| Object::Goal(o).encode()),
            v["obligation"].as_str().map(unhex),
            "the obligation of {}",
            v["name"]
        );
        assert_eq!(
            sketch.map(|c| Object::Construction(c).encode()),
            v["sketch"].as_str().map(unhex),
            "the sketch of {}",
            v["name"]
        );
    }
}

#[cfg(feature = "lean4")]
#[test]
fn lean4_identity() {
    use cronch_protocol::lean4::{self, kernel::Ref, translate, Name, NamePart};
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct IdentityFile {
        vectors: Vec<IdentityVector>,
        sources: Vec<SourceVector>,
    }
    #[derive(Deserialize)]
    struct IdentityVector {
        name: String,
        goal: String,
        identity_key: String,
        identity: String,
    }
    #[derive(Deserialize)]
    struct SourceVector {
        name: String,
        export: String,
        fixed: BTreeMap<String, (String, String, String)>,
        identity_key: String,
        identity: String,
    }
    let text = std::fs::read_to_string(root().join("vectors/lean4-identity.json")).unwrap();
    let file = serde_json::from_str::<IdentityFile>(&text).unwrap();
    assert!(!file.vectors.is_empty());
    // The goals are in the language of 4.35.0's built-ins.
    let (lh, builtins) = lean4_translation("lean4/builtins.ndjson", &BTreeMap::new());
    let Some(Object::Language(language)) = builtins.objects.get(&lh) else {
        panic!("no language")
    };
    for v in file.vectors {
        let Object::Goal(g) = Object::decode(&unhex(&v.goal)).unwrap() else {
            panic!("not a goal: {}", v.name)
        };
        assert_eq!(g.language, lh, "{}", v.name);
        let key = lean4::identity_key(&g, language).expect(&v.name);
        assert_eq!(hex(&key), v.identity_key, "identity key: {}", v.name);
        assert_eq!(
            lean4::identity(&g, language).unwrap().to_string(),
            v.identity,
            "identity: {}",
            v.name
        );
    }
    let name = |s: &str| -> Name { s.split('.').map(|p| NamePart::Str(p.into())).collect() };
    let table = lean4::table_of(language).unwrap();
    for v in file.sources {
        let x = translate::Export::parse(
            &std::fs::read_to_string(root().join("vectors").join(&v.export)).unwrap(),
        )
        .unwrap();
        let fixed: BTreeMap<Name, Ref> = v
            .fixed
            .iter()
            .map(|(n, (kind, c, g))| {
                assert_eq!(kind, "value");
                (name(n), Ref::Value(c.parse().unwrap(), g.parse().unwrap()))
            })
            .collect();
        let mut with = builtins.refs.clone();
        with.extend(fixed);
        let (l, t) = translate::translate_language(&x, &with).unwrap();
        assert_eq!(&l, language, "{}", v.name);
        let ty = translate::declared_type(&x, &t, &table, &name("sha256_identity")).unwrap();
        let key = lean4::identity_key_of(language, &ty).expect(&v.name);
        assert_eq!(hex(&key), v.identity_key, "identity key: {}", v.name);
        assert_eq!(
            cronch_protocol::Hash::of(&key).to_string(),
            v.identity,
            "identity: {}",
            v.name
        );
    }
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[derive(Deserialize)]
struct ExchangeFile {
    vectors: Vec<ExchangeVector>,
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[derive(Deserialize)]
struct ExchangeVector {
    name: String,
    kind: String,
    hex: String,
    valid: bool,
    request: Option<String>,
    request_hash: Option<String>,
    receiver: Option<String>,
    host: Option<String>,
    ruling_signed_bytes: Option<String>,
    head_signed_bytes: Option<String>,
    digest: Option<String>,
    key: Option<String>,
    construction: Option<String>,
    opening: Option<String>,
    error: Option<String>,
    goal: Option<String>,
    receipts: Option<Vec<String>>,
    holder: Option<Vec<String>>,
    accepted: Option<bool>,
}

// The `cddl` crate cannot match a map key against a `.regexp`, so units and languages are checked
// as text.
#[cfg(all(feature = "exchange", feature = "crypto"))]
fn exchange_conforms(rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec/exchange-v1.cddl")).unwrap();
    let mut extension = extension;
    for occurrence in ["+ ", ""] {
        let original = format!("\"price\": {{ {occurrence}unit => amount }},");
        assert!(extension.contains(&original));
        let any_text = format!("\"price\": {{ {occurrence}tstr => amount }},");
        extension = extension.replace(&original, &any_text);
    }
    let original = "\"checkers\": { + hash-text => rule },";
    assert!(extension.contains(original));
    extension = extension.replace(original, "\"checkers\": { + tstr => rule },");
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

/// Whether the `exchange/v1` parts of `envelope`, whose encoding is `bytes`, match the
/// extension's CDDL.
#[cfg(all(feature = "exchange", feature = "crypto"))]
fn exchange_parts_conform(envelope: &Envelope, bytes: &[u8]) -> bool {
    use cronch_protocol::exchange::NAMESPACE;
    use cronch_protocol::Call;
    let data = envelope
        .data(NAMESPACE)
        .is_none_or(|d| exchange_conforms("offer", d));
    let ours = match &envelope.payload {
        Payload::Call(Call::Extension(e)) => e.namespace() == NAMESPACE,
        Payload::Response(Response {
            result: Outcome::Extension(e),
            ..
        }) => e.namespace() == NAMESPACE,
        _ => false,
    };
    let part = !ours
        || exchange_conforms(
            "sealed / dispute / ruling / entry / commit / reveal / head / read / entries",
            &extension_part(bytes),
        );
    data && part
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[test]
fn exchange() {
    use cronch_protocol::exchange::{self, Discard, OpenError, Ruling, Sealed};
    use cronch_protocol::{signed, Call, Key};

    let open_error = |e: OpenError| match e {
        OpenError::Lock => "lock",
        OpenError::Tag => "tag",
        OpenError::Construction => "construction",
    };
    let text = std::fs::read_to_string(root().join("vectors/exchange-v1.json")).unwrap();
    for v in serde_json::from_str::<ExchangeFile>(&text).unwrap().vectors {
        let bytes = unhex(&v.hex);
        let envelope = Envelope::decode(&bytes).unwrap();
        assert!(conforms("message", &bytes), "core CDDL: {}", v.name);
        assert_eq!(
            envelope.encode(),
            bytes,
            "re-encoded differently: {}",
            v.name
        );
        match v.kind.as_str() {
            "message" => {
                let got = exchange::check(&envelope);
                assert_eq!(got.is_ok(), v.valid, "{}: {got:?}", v.name);
                let matches = exchange_parts_conform(&envelope, &bytes);
                if v.valid {
                    assert!(matches, "doesn't match the CDDL: {}", v.name);
                    assert_eq!(
                        Some(envelope.request_hash().to_string()),
                        v.request_hash,
                        "request hash: {}",
                        v.name
                    );
                    if let Some(receiver) = &v.receiver {
                        let receiver: Key = receiver.parse().unwrap();
                        assert!(signed::verify(&envelope, &[receiver]).unwrap().is_some());
                    }
                    if let Payload::Response(r) = &envelope.payload {
                        if let Some(ruling) = Ruling::of(&r.result).unwrap() {
                            assert!(exchange::verify_ruling(&ruling), "signature: {}", v.name);
                            assert_eq!(Some(hex(&ruling.signed_bytes())), v.ruling_signed_bytes);
                        }
                    }
                    if let Payload::Call(c) = &envelope.payload {
                        if let Some(head) = exchange::Head::of(c).unwrap() {
                            assert_eq!(Some(hex(&head.signed_bytes())), v.head_signed_bytes);
                        }
                        if let Some(reveal) = exchange::Reveal::of(c).unwrap() {
                            assert_eq!(reveal.digest().map(|d| d.to_string()), v.digest);
                        }
                    }
                } else {
                    assert_eq!(v.error.as_deref(), Some("invalid"), "{}", v.name);
                    // Requirements, the payload's kind, units, languages, the order of a rule's
                    // checkers, and lengths with no upper bound are beyond the CDDL.
                    let beyond_cddl = [
                        "an offer that doesn't require exchange/v1",
                        "an offer whose signature is not required",
                        "an unsigned offer",
                        "exchange/v1 data on a fetch",
                        "a price in a unit that isn't an extension name",
                        "a sealed construction whose ciphertext is 15 bytes",
                        "a sealed construction whose signature is not required",
                        "an unsigned sealed construction",
                        "a dispute whose signature is not required",
                        "an entry whose signature is not required",
                        "an unsigned entry",
                        "entries whose signature is not required",
                        "unsigned entries",
                        "a rule whose checkers are not in ascending order",
                        "a rule that lists a checker twice",
                        "a rule for a language named by its name",
                        "a rule for a language whose text has padding bits that are not zero",
                    ];
                    assert_eq!(
                        matches,
                        beyond_cddl.contains(&v.name.as_str()),
                        "CDDL: {}",
                        v.name
                    );
                }
            }
            "open" => {
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                let sealed = Sealed::of(&r.result).unwrap().unwrap();
                match exchange::open(&sealed, &unhex(v.key.as_ref().unwrap())) {
                    Ok(c) => {
                        assert!(v.valid, "opened: {}", v.name);
                        assert_eq!(
                            Some(Object::Construction(c).content_hash().to_string()),
                            v.construction,
                            "{}",
                            v.name
                        );
                    }
                    Err(e) => {
                        assert!(!v.valid, "didn't open: {}", v.name);
                        assert_eq!(v.error.as_deref(), Some(open_error(e)), "{}", v.name);
                    }
                }
            }
            "exchange" => {
                let request = Envelope::decode(&unhex(v.request.as_ref().unwrap())).unwrap();
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                let got = if exchange::Entry::of(&r.result).is_ok_and(|e| e.is_some()) {
                    exchange::accept_entry(&request, &envelope).map(|_| ())
                } else if exchange::Entries::of(&r.result).is_ok_and(|e| e.is_some()) {
                    let host: Key = v.host.as_ref().unwrap().parse().unwrap();
                    exchange::accept_entries(&request, &envelope, &host).map(|_| ())
                } else if matches!(request.payload, Payload::Call(Call::Extension(_))) {
                    exchange::accept_ruling(&request, r).map(|_| ())
                } else {
                    exchange::accept_sealed(&request, &envelope).map(|_| ())
                };
                let got = got.map_err(|e| match e {
                    Discard::OtherExchange => "exchange",
                    Discard::BadSignature => "signature",
                    Discard::Mismatch(_) | Discard::Invalid(_) => "mismatch",
                });
                assert_eq!(got.err(), v.error.as_deref(), "{}", v.name);
                assert_eq!(got.is_ok(), v.valid, "{}", v.name);
            }
            "dispute" => {
                let arbiter: Key = v.receiver.as_ref().unwrap().parse().unwrap();
                assert!(signed::verify(&envelope, &[arbiter]).unwrap().is_some());
                match exchange::arbitrate(&envelope, &arbiter) {
                    Some(evidence) => {
                        assert!(v.valid, "established: {}", v.name);
                        assert_eq!(Some(evidence.request.to_string()), v.request);
                        assert_eq!(Some(evidence.construction.to_string()), v.construction);
                        match evidence.opened {
                            Ok(c) => assert_eq!(
                                Some(c.content_hash().to_string()),
                                v.construction,
                                "{}",
                                v.name
                            ),
                            Err(e) => {
                                assert_eq!(v.opening.as_deref(), Some(open_error(e)), "{}", v.name)
                            }
                        }
                    }
                    None => {
                        assert!(!v.valid, "not established: {}", v.name);
                        assert_eq!(v.error.as_deref(), Some("evidence"), "{}", v.name);
                    }
                }
            }
            "acceptance" => {
                let offer = exchange::Offer::of(&envelope).unwrap().unwrap();
                let Object::Goal(goal) = Object::decode(&unhex(&v.goal.unwrap())).unwrap() else {
                    panic!("not a goal: {}", v.name)
                };
                let receipts: Vec<_> = v
                    .receipts
                    .unwrap()
                    .iter()
                    .map(|r| match Object::decode(&unhex(r)).unwrap() {
                        o @ (Object::CheckReceipt(_) | Object::CheckRun(_)) => o,
                        _ => panic!("neither a check receipt nor a check run: {}", v.name),
                    })
                    .collect();
                let holder: Vec<Key> = v
                    .holder
                    .unwrap()
                    .iter()
                    .map(|k| k.parse().unwrap())
                    .collect();
                let construction = v.construction.as_ref().unwrap().parse().unwrap();
                let posting = offer.posting().unwrap();
                let accepted = posting.accepts(&goal, &construction, &receipts, &holder);
                assert_eq!(Some(accepted), v.accepted, "{}", v.name);
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        }
    }
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[derive(Deserialize)]
struct LogFile {
    vectors: Vec<LogVector>,
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[derive(Deserialize)]
struct LogVector {
    name: String,
    kind: String,
    hex: String,
    valid: bool,
    error: Option<String>,
    log: Option<String>,
    reveal: Option<u64>,
    clock: Option<String>,
    bounty: Option<usize>,
    accepted: Option<std::collections::BTreeMap<String, Vec<String>>>,
    language: Option<String>,
    passed: Option<std::collections::BTreeMap<String, Vec<String>>>,
    state: Option<String>,
    closed: Option<u64>,
    payments: Option<Vec<PaymentVector>>,
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[derive(Deserialize, Debug, PartialEq)]
struct PaymentVector {
    commit: usize,
    party: String,
    effort: u64,
    amount: u64,
}

#[cfg(all(feature = "exchange", feature = "crypto"))]
#[test]
fn exchange_log() {
    use cronch_protocol::exchange::{self, Item, LogError, Payout};

    let text = std::fs::read_to_string(root().join("vectors/exchange-v1-log.json")).unwrap();
    for v in serde_json::from_str::<LogFile>(&text).unwrap().vectors {
        let cbor::Value::Array(items) = cbor::decode(&unhex(&v.hex)).unwrap() else {
            panic!("not an array: {}", v.name)
        };
        let encodings: Vec<Vec<u8>> = items
            .into_iter()
            .map(|item| match item {
                cbor::Value::Bytes(b) => b,
                _ => panic!("not a byte string: {}", v.name),
            })
            .collect();
        let got = exchange::read(&encodings);
        let error = got.as_ref().err().map(|e| match e {
            LogError::Entry => "entry",
            LogError::Terms => "terms",
            LogError::Chain => "chain",
            LogError::Time => "time",
            LogError::Body => "body",
        });
        assert_eq!(error, v.error.as_deref(), "{}", v.name);
        assert_eq!(got.is_ok(), v.valid, "{}", v.name);
        let Ok(log) = got else {
            let entries = encodings.iter().all(|e| exchange_conforms("entry", e));
            assert_eq!(entries, error != Some("entry"), "{}", v.name);
            continue;
        };
        for (at, entry) in log.entries.iter().enumerate() {
            assert_eq!(entry.encode(), encodings[at], "{}", v.name);
            assert!(exchange_conforms("entry", &encodings[at]), "{}", v.name);
            let terms = exchange_conforms("terms", &entry.body);
            assert_eq!(terms, at == 0, "{}", v.name);
        }
        match v.kind.as_str() {
            "log" => {
                assert_eq!(Some(log.name.to_string()), v.log, "{}", v.name);
                assert_eq!(Some(log.terms.reveal), v.reveal, "{}", v.name);
                assert_eq!(Some(format!("e{}", log.terms.clock)), v.clock, "{}", v.name);
            }
            "payout" => {
                let accepted: std::collections::BTreeMap<usize, Vec<cronch_protocol::Hash>> = v
                    .accepted
                    .unwrap()
                    .into_iter()
                    .map(|(at, holes)| {
                        let holes = holes.iter().map(|h| h.parse().unwrap()).collect();
                        (at.parse().unwrap(), holes)
                    })
                    .collect();
                let position = v.bounty.unwrap();
                let Item::Bounty {
                    amount, posting, ..
                } = &log.items[position]
                else {
                    panic!("not an offer: {}", v.name)
                };
                if let Some(passed) = v.passed {
                    let language = v.language.unwrap().parse().unwrap();
                    let met: std::collections::BTreeSet<usize> = passed
                        .iter()
                        .filter(|(_, checkers)| {
                            let checkers = checkers.iter().map(|c| c.parse().unwrap()).collect();
                            posting.rule(&language).is_some_and(|r| r.met(&checkers))
                        })
                        .map(|(at, _)| at.parse().unwrap())
                        .collect();
                    assert!(met.iter().eq(accepted.keys()), "{}", v.name);
                }
                let (state, closed, payments) = match exchange::payout(&log, position, &accepted) {
                    Some(Payout::Open) => ("open", None, None),
                    Some(Payout::Expired) => ("expired", None, None),
                    Some(Payout::Settled { closed, payments }) => {
                        let rows: Vec<PaymentVector> = payments
                            .into_iter()
                            .map(|p| PaymentVector {
                                commit: p.order,
                                party: p.party,
                                effort: p.effort,
                                amount: p.amount,
                            })
                            .collect();
                        let paid: u64 = rows.iter().map(|r| r.amount).sum();
                        let effort: u64 = rows.iter().map(|r| r.effort).sum();
                        assert_eq!(paid, if effort == 0 { 0 } else { *amount }, "{}", v.name);
                        ("settled", Some(closed), Some(rows))
                    }
                    None => panic!("no bounty: {}", v.name),
                };
                assert_eq!(Some(state), v.state.as_deref(), "{}", v.name);
                assert_eq!(closed, v.closed, "{}", v.name);
                assert_eq!(payments, v.payments, "{}", v.name);
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        }
    }
}

#[derive(Deserialize)]
struct SignaturesFile {
    signatures: Vec<SignatureVector>,
    generate: Vec<GenerateVector>,
}

#[derive(Deserialize)]
struct GenerateVector {
    name: String,
    schema: String,
    value: String,
    valid: bool,
}

#[derive(Deserialize)]
struct SignatureVector {
    name: String,
    definition: String,
    content_hash: String,
}

#[test]
fn signatures() {
    let text = std::fs::read_to_string(root().join("vectors/signatures.json")).unwrap();
    let file: SignaturesFile = serde_json::from_str(&text).unwrap();
    assert_eq!(file.signatures.len(), 3);
    assert!(!file.generate.is_empty());
    for v in file.signatures {
        let bytes = unhex(&v.definition);
        let Object::Definition(d) = Object::decode(&bytes).unwrap() else {
            panic!("{}: not a definition", v.name);
        };
        // The one language of `effects`.
        let effects = cronch_protocol::language::effects_language();
        assert_eq!(d.language, effects.content_hash(), "{}", v.name);
        let hash = Object::Definition(d.clone()).content_hash();
        assert_eq!(hash.to_string(), v.content_hash, "{}", v.name);
        let cbor::Value::Map(body) = &d.body else {
            panic!("{}: body", v.name);
        };
        let Some((_, cbor::Value::Text(text))) = body.iter().find(|(k, _)| k == b"cddl") else {
            panic!("{}: cddl", v.name);
        };
        let text = String::from_utf8(text.clone()).unwrap();
        if v.name == "llm" {
            // A finished `generate` carries its value; one that did not finish carries none.
            let response = |fields: &[(&str, &str)]| {
                cbor::encode(&cbor::Value::Map(
                    fields
                        .iter()
                        .map(|(k, v)| {
                            (
                                k.as_bytes().to_vec(),
                                cbor::Value::Text(v.as_bytes().to_vec()),
                            )
                        })
                        .collect(),
                ))
            };
            let matches = |bytes: &[u8]| {
                let spec = format!("root = llm-generate-response\n{text}");
                cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
            };
            assert!(matches(&response(&[
                ("value", "\"reject\""),
                ("stop", "end")
            ])));
            assert!(matches(&response(&[("stop", "max_tokens")])));
            assert!(!matches(&response(&[("stop", "end")])));
            assert!(!matches(&response(&[
                ("value", "\"reject\""),
                ("stop", "refused")
            ])));
        }
    }
    for v in file.generate {
        let schema = serde_json::from_str(&v.schema).unwrap();
        let validator = jsonschema::draft202012::new(&schema).unwrap();
        let valid = serde_json::from_str(&v.value).is_ok_and(|value| validator.is_valid(&value));
        assert_eq!(valid, v.valid, "generate: {}", v.name);
    }
}

#[cfg(all(feature = "effects", feature = "crypto"))]
#[derive(Deserialize)]
struct EffectsVector {
    name: String,
    kind: String,
    valid: bool,
    error: Option<String>,
    hex: Option<String>,
    request: Option<String>,
    request_hash: Option<String>,
    receiver: Option<String>,
    outcome_signed_bytes: Option<String>,
    entries: Option<Vec<String>>,
    leaves: Option<Vec<String>>,
    head: Option<EffectsHead>,
}

#[cfg(all(feature = "effects", feature = "crypto"))]
#[derive(Deserialize)]
struct EffectsHead {
    size: u64,
    root: String,
}

#[cfg(all(feature = "effects", feature = "crypto"))]
fn conforms_with_effects(rule: &str, bytes: &[u8]) -> bool {
    let spec = ["effects-v1.cddl", "execution-v1.cddl", "budget-v1.cddl"]
        .iter()
        .map(|f| std::fs::read_to_string(root().join("spec").join(f)).unwrap())
        .fold(cddl(rule), |spec, file| format!("{spec}\n{file}"));
    // As in `cddl`, map keys that are units are checked as text here.
    let original = "spent = { * unit => amount }";
    assert!(spec.contains(original));
    let spec = spec.replace(original, "spent = { * tstr => amount }");
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(all(feature = "effects", feature = "crypto"))]
#[test]
fn effects() {
    use cronch_protocol::effects::{self, Discard, Entry, TreeHead};
    use cronch_protocol::{signed, Key};

    #[derive(Deserialize)]
    struct File {
        vectors: Vec<EffectsVector>,
    }
    let text = std::fs::read_to_string(root().join("vectors/effects-v1.json")).unwrap();
    for v in serde_json::from_str::<File>(&text).unwrap().vectors {
        let head = |h: TreeHead| {
            let expected = v.head.as_ref().unwrap();
            assert_eq!(h.size, expected.size, "size: {}", v.name);
            assert_eq!(hex(&h.root), expected.root, "root: {}", v.name);
        };
        match v.kind.as_str() {
            "tree" => {
                let leaves: Vec<Vec<u8>> = v.leaves.iter().flatten().map(|l| unhex(l)).collect();
                head(TreeHead::of(&leaves));
                continue;
            }
            "transcript" => {
                let encodings: Vec<Vec<u8>> =
                    v.entries.iter().flatten().map(|e| unhex(e)).collect();
                let entries: Result<Vec<Entry>, _> =
                    encodings.iter().map(|e| Entry::decode(e)).collect();
                let cddl_ok = encodings.iter().all(|e| conforms_with_effects("entry", e));
                match entries {
                    Ok(entries) => {
                        assert!(v.valid, "accepted an invalid vector: {}", v.name);
                        assert!(cddl_ok, "doesn't match the CDDL: {}", v.name);
                        for (entry, bytes) in entries.iter().zip(&encodings) {
                            assert_eq!(&entry.encode(), bytes, "re-encoded: {}", v.name);
                        }
                        head(TreeHead::of_transcript(&entries));
                        head(TreeHead::of(&encodings));
                    }
                    Err(_) => {
                        assert!(!v.valid, "rejected a valid vector: {}", v.name);
                        assert_eq!(v.error.as_deref(), Some("invalid"), "{}", v.name);
                        assert!(!cddl_ok, "CDDL: {}", v.name);
                    }
                }
                continue;
            }
            _ => {}
        }
        let bytes = unhex(v.hex.as_ref().unwrap());
        let envelope = Envelope::decode(&bytes).unwrap();
        assert!(conforms("message", &bytes), "core CDDL: {}", v.name);
        let got = match v.kind.as_str() {
            "message" => effects::check(&envelope).map_err(|_| "invalid"),
            "exchange" => {
                let request = Envelope::decode(&unhex(v.request.as_ref().unwrap())).unwrap();
                let Payload::Response(r) = &envelope.payload else {
                    panic!("not a response: {}", v.name)
                };
                effects::accept(&request, r)
                    .map(|_| ())
                    .map_err(|e| match e {
                        Discard::OtherRequest => "request",
                        Discard::OtherProgram => "program",
                        Discard::BadSignature => "signature",
                        _ => "mismatch",
                    })
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        let ours = matches!(
            &envelope.payload,
            Payload::Call(cronch_protocol::Call::Extension(_))
        ) || matches!(&envelope.payload, Payload::Response(r) if matches!(r.result, Outcome::Extension(_)));
        let matches = ours && conforms_with_effects("run / outcome", &extension_part(&bytes));
        match got {
            Ok(()) => {
                assert!(v.valid, "accepted an invalid vector: {}", v.name);
                if v.kind != "message" {
                    continue;
                }
                assert_eq!(envelope.encode(), bytes, "re-encoded: {}", v.name);
                assert_eq!(
                    Some(envelope.request_hash().to_string()),
                    v.request_hash,
                    "request hash: {}",
                    v.name
                );
                assert_eq!(matches, ours, "doesn't match the CDDL: {}", v.name);
                if let Some(receiver) = &v.receiver {
                    let receiver: Key = receiver.parse().unwrap();
                    assert!(signed::verify(&envelope, &[receiver]).unwrap().is_some());
                }
                if let Payload::Response(r) = &envelope.payload {
                    if let Some(outcome) = effects::Outcome::of(&r.result).unwrap() {
                        assert!(effects::verify_outcome(&outcome), "signature: {}", v.name);
                        assert_eq!(
                            Some(hex(&outcome.signed_bytes())),
                            v.outcome_signed_bytes,
                            "signed bytes: {}",
                            v.name
                        );
                    }
                }
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some(e), "error: {}", v.name);
                if v.kind == "message" {
                    // Signing requirements and orders are beyond the CDDL.
                    let beyond_cddl = [
                        "a run whose signature is not required",
                        "an unsigned run",
                        "a run whose grant is out of order",
                        "a run whose grant names one signature twice",
                        "a run with a permission whose operations are out of order",
                        "an outcome spent in a bare unit",
                    ];
                    assert_eq!(
                        matches,
                        beyond_cddl.contains(&v.name.as_str()),
                        "CDDL: {}",
                        v.name
                    );
                }
            }
        }
    }
}
