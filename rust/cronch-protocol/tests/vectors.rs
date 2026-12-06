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
    header: Option<String>,
    hash: Option<String>,
    request_hash: Option<String>,
    error: Option<String>,
    not_understood: Option<Vec<String>>,
    discard: Option<bool>,
    #[cfg_attr(not(feature = "deadline"), allow(dead_code))]
    timeout_ms: Option<u64>,
    #[cfg_attr(not(feature = "ed25519"), allow(dead_code))]
    key: Option<String>,
    #[cfg_attr(not(feature = "ed25519"), allow(dead_code))]
    signed_bytes: Option<String>,
    #[cfg_attr(not(feature = "ed25519"), allow(dead_code))]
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

#[cfg(any(feature = "deadline", feature = "ed25519"))]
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

#[cfg(feature = "ed25519")]
#[test]
fn signed() {
    use cronch_protocol::{signed, PublicKey, Signed};
    for v in load("signed-v1.json") {
        let envelope = Envelope::decode(&unhex(&v.hex)).unwrap();
        let data = envelope.data(signed::NAMESPACE).unwrap();
        let receiver: Vec<PublicKey> = v.receiver.iter().map(|k| k.parse().unwrap()).collect();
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
                        &decoded.key,
                        decoded.audience.as_ref()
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
                assert_eq!(
                    extension_conforms("signed-v1.cddl", "signed", data),
                    kind != "invalid",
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
                let header = object.header();
                assert_eq!(Some(hex(&header)), v.header, "header: {}", v.name);
                assert_eq!(
                    Some(object.content_hash().to_string()),
                    v.hash,
                    "hash: {}",
                    v.name
                );
                assert!(
                    conforms("goal / construction / definition", &bytes),
                    "doesn't match the CDDL: {}",
                    v.name
                );
                assert!(
                    conforms(
                        "goal-header / construction-header / definition-header",
                        &header
                    ),
                    "header doesn't match the CDDL: {}",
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
                    None => assert!(v.not_understood.is_none() && v.discard.is_none()),
                }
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
    use cronch_protocol::{Hash, Header};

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
                p.verify_root(&Header::from(&subject), &expected.unwrap())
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
    all(feature = "execution", feature = "ed25519")
))]
#[derive(Deserialize)]
struct MessageFile {
    vectors: Vec<MessageVector>,
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "execution", feature = "ed25519")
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
    error: Option<String>,
    #[cfg_attr(not(all(feature = "execution", feature = "ed25519")), allow(dead_code))]
    receiver: Option<String>,
    #[cfg_attr(not(all(feature = "execution", feature = "ed25519")), allow(dead_code))]
    receipt_signed_bytes: Option<String>,
    #[cfg_attr(not(all(feature = "execution", feature = "ed25519")), allow(dead_code))]
    earlier: Option<Vec<String>>,
}

#[cfg(any(
    feature = "reuse",
    feature = "jobs",
    all(feature = "exchange", feature = "ed25519"),
    all(feature = "execution", feature = "ed25519"),
    all(feature = "revocation", feature = "ed25519")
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
    all(feature = "exchange", feature = "ed25519"),
    all(feature = "execution", feature = "ed25519"),
    all(feature = "revocation", feature = "ed25519")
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
    all(feature = "execution", feature = "ed25519")
))]
fn conforms_with_core(file: &str, rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec").join(file)).unwrap();
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(feature = "reuse")]
#[test]
fn reuse() {
    use cronch_protocol::reuse::{self, Lookup, Matches};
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
                reuse::accept(&request, r)
                    .map(|_| ())
                    .map_err(|_| "mismatch")
            }
            kind => panic!("unknown kind {kind}: {}", v.name),
        };
        let part = extension_part(&bytes);
        let matches = conforms_with_core("reuse-v1.cddl", "lookup / matches", &part);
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
                match &envelope.payload {
                    Payload::Call(c) => assert_eq!(
                        Some(Lookup::of(c).unwrap().unwrap().identity.to_string()),
                        v.identity,
                        "identity: {}",
                        v.name
                    ),
                    Payload::Response(r) => {
                        let list = Matches::of(&r.result).unwrap().unwrap().constructions;
                        let list: Vec<String> = list.iter().map(|h| h.to_string()).collect();
                        assert_eq!(Some(list), v.constructions, "constructions: {}", v.name);
                    }
                    Payload::Object(_) => panic!("an object: {}", v.name),
                }
            }
            Err(e) => {
                assert!(!v.valid, "rejected a valid vector: {}: {e}", v.name);
                assert_eq!(v.error.as_deref(), Some(e), "error: {}", v.name);
                if v.kind == "message" {
                    // The order of `constructions`, and a hash's code, are beyond the CDDL.
                    let beyond_cddl = [
                        "matches out of order",
                        "matches with a repeat",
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

#[cfg(all(feature = "execution", feature = "ed25519"))]
#[test]
fn execution() {
    use cronch_protocol::execution::{self, Discard, Receipt};
    use cronch_protocol::{signed, Hash, Payload, PublicKey};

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
                    let receiver: PublicKey = receiver.parse().unwrap();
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
fn lean4_translation(file: &str) -> cronch_protocol::lean4::translate::Translation {
    use cronch_protocol::lean4::{self, translate};
    let text = std::fs::read_to_string(root().join("vectors").join(file)).unwrap();
    let x = translate::Export::parse(&text).unwrap();
    translate::translate(&x, "lean4@1", lean4::version("lean4@1").unwrap().builtins).unwrap()
}

#[cfg(feature = "lean4")]
fn lean4_ref(r: &cronch_protocol::lean4::kernel::Ref) -> serde_json::Value {
    use cronch_protocol::lean4::kernel::Ref;
    match r {
        Ref::Def(h) => serde_json::json!(["def", h.to_string()]),
        Ref::Member(h, i) => serde_json::json!(["member", h.to_string(), i]),
        Ref::Own(i) => serde_json::json!(["self", i]),
        Ref::Lemma(h) => serde_json::json!(["lemma", h.to_string()]),
        Ref::Value(h) => serde_json::json!(["value", h.to_string()]),
        Ref::Hole(h) => serde_json::json!(["hole", h.to_string()]),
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

#[cfg(feature = "lean4")]
#[test]
fn lean4() {
    use cronch_protocol::lean4::{self, citation_name, hole_name};
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct LeanFile {
        vectors: Vec<LeanVector>,
        compositions: Vec<LeanComposition>,
        definitions: Vec<LeanDefinition>,
        translations: Vec<LeanTranslation>,
    }

    #[derive(Deserialize)]
    struct LeanDefinition {
        name: String,
        definition: String,
        objects: Vec<String>,
        translations: Vec<String>,
        release: String,
        export: Option<String>,
        axioms: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct LeanVector {
        name: String,
        goal: Option<String>,
        construction: Option<String>,
        definition: Option<String>,
        valid: bool,
        hole_name: Option<String>,
        citation_name: Option<String>,
    }

    #[derive(Deserialize)]
    struct LeanComposition {
        name: String,
        construction: String,
        objects: Vec<String>,
        translations: Vec<String>,
        filling: BTreeMap<String, String>,
        module: Option<String>,
        open: Option<Vec<String>>,
        release: Option<String>,
        export: Option<String>,
        axioms: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct LeanTranslation {
        export: String,
        objects: Vec<String>,
        refs: BTreeMap<String, serde_json::Value>,
        untranslated: Vec<String>,
    }

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(
            conforms("goal / construction / definition", &bytes),
            "core CDDL: {hex}"
        );
        Object::decode(&bytes).unwrap()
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
            if v.valid {
                assert_eq!(
                    Some(hole_name(&goal.content_hash())),
                    v.hole_name,
                    "{}",
                    v.name
                );
            }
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
        if v.valid {
            assert_eq!(
                Some(citation_name(&c.content_hash())),
                v.citation_name,
                "{}",
                v.name
            );
        }
    }

    let mut pool = BTreeMap::new();
    for t in &file.translations {
        let made = lean4_translation(&t.export);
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
    let builtins = &pool["lean4/builtins.ndjson"];
    for b in lean4::version("lean4@1").unwrap().builtins {
        let name: lean4::Name = b
            .name
            .split('.')
            .map(|p| lean4::NamePart::Str(p.into()))
            .collect();
        assert_eq!(
            builtins.refs.get(&name),
            Some(&b.reference),
            "the built-in {}",
            b.name
        );
    }

    for v in file.compositions {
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
            let composed = lean4::source::module_with_open_holes(&c, &objects, &filling).ok();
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
                lean4::source::module(&c, &objects, &filling).ok(),
                complete,
                "{}",
                v.name
            );
            continue;
        };
        let export = lean4::export_with_open_holes(&c, &objects, &filling, &release).ok();
        assert_eq!(
            export.as_ref().map(|e| e.formed.clone()),
            v.export,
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
            lean4::export(&c, &objects, &filling, &release).ok(),
            complete,
            "{}",
            v.name
        );
        if let Some(e) = export {
            let axioms = lean4::axioms_with_open_holes(&c, &objects, &filling).unwrap();
            let found: Vec<String> = axioms.formed.iter().map(|h| h.to_string()).collect();
            assert_eq!(Some(found), v.axioms, "axioms: {}", v.name);
            assert_eq!(axioms.open, e.open, "{}", v.name);
            assert_eq!(
                lean4::axioms(&c, &objects, &filling).is_ok(),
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
        let export = lean4::export_definition(&d, &objects, &v.release).ok();
        assert_eq!(export, v.export, "export: {}", v.name);
        if export.is_some() {
            let axioms: Vec<String> = lean4::definition_axioms(&d, &objects)
                .unwrap()
                .iter()
                .map(|h| h.to_string())
                .collect();
            assert_eq!(Some(axioms), v.axioms, "axioms: {}", v.name);
        }
    }
}

#[cfg(feature = "verus")]
#[test]
fn verus() {
    use cronch_protocol::verus::{self, citation_name, hole_name};
    use cronch_protocol::Hash;
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    struct VerusFile {
        vectors: Vec<VerusVector>,
    }

    #[derive(Deserialize)]
    struct VerusVector {
        name: String,
        goal: Option<String>,
        definition: Option<String>,
        construction: Option<String>,
        valid: bool,
        hole_name: Option<String>,
        citation_name: Option<String>,
        objects: Option<Vec<String>>,
        filling: Option<BTreeMap<String, String>>,
        module: Option<String>,
        open: Option<Vec<String>>,
        #[serde(default)]
        falsum: bool,
    }

    let object = |hex: &str| {
        let bytes = unhex(hex);
        assert!(
            conforms("goal / construction / definition", &bytes),
            "core CDDL: {hex}"
        );
        Object::decode(&bytes).unwrap()
    };
    let text = std::fs::read_to_string(root().join("vectors/verus.json")).unwrap();
    let vectors = serde_json::from_str::<VerusFile>(&text).unwrap().vectors;
    assert!(vectors.iter().any(|v| v.module.is_some()));
    for v in vectors {
        if let Some(d) = &v.definition {
            let Object::Definition(d) = object(d) else {
                panic!("not a definition: {}", v.name)
            };
            assert_eq!(verus::check_definition(&d).is_ok(), v.valid, "{}", v.name);
            if v.valid {
                assert_eq!(
                    Some(citation_name(&d.content_hash())),
                    v.citation_name,
                    "{}",
                    v.name
                );
            }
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
            assert_eq!(verus::is_falsum(&goal), v.falsum, "falsum: {}", v.name);
            if v.valid {
                assert_eq!(
                    Some(hole_name(&goal.content_hash())),
                    v.hole_name,
                    "{}",
                    v.name
                );
            }
            continue;
        };
        let Object::Construction(c) = object(c) else {
            panic!("not a construction: {}", v.name)
        };
        assert_eq!(
            verus::check_construction(&c, &goal).is_ok(),
            v.valid,
            "{}",
            v.name
        );
        if !v.valid {
            continue;
        }
        assert_eq!(
            Some(citation_name(&c.content_hash())),
            v.citation_name,
            "{}",
            v.name
        );
        let mut objects: BTreeMap<Hash, Object> = v
            .objects
            .unwrap()
            .iter()
            .map(|hex| object(hex))
            .map(|o| (o.content_hash(), o))
            .collect();
        objects.insert(goal.content_hash(), Object::Goal(goal));
        let filling = v
            .filling
            .unwrap()
            .iter()
            .map(|(g, c)| (g.parse().unwrap(), c.parse().unwrap()))
            .collect();
        let composed = verus::module_with_open_holes(&c, &objects, &filling).ok();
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
            verus::module(&c, &objects, &filling).ok(),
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
    spec_langs: Option<BTreeSet<String>>,
    keys: Option<BTreeSet<String>>,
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
        assert_eq!(Some(d.spec_langs()), v.spec_langs.as_ref(), "{}", v.name);
        let keys: BTreeSet<String> = d.keys().iter().map(|k| hex(k)).collect();
        assert_eq!(Some(&keys), v.keys.as_ref(), "{}", v.name);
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
        #[serde(default)]
        falsum: bool,
    }
    #[derive(Deserialize)]
    struct SourceVector {
        name: String,
        export: String,
        fixed: BTreeMap<String, (String, String)>,
        identity_key: String,
        identity: String,
    }
    let text = std::fs::read_to_string(root().join("vectors/lean4-identity.json")).unwrap();
    let file = serde_json::from_str::<IdentityFile>(&text).unwrap();
    assert!(!file.vectors.is_empty());
    for v in file.vectors {
        let Object::Goal(g) = Object::decode(&unhex(&v.goal)).unwrap() else {
            panic!("not a goal: {}", v.name)
        };
        let key = lean4::identity_key(&g).expect(&v.name);
        assert_eq!(hex(&key), v.identity_key, "identity key: {}", v.name);
        assert_eq!(
            lean4::identity(&g).unwrap().to_string(),
            v.identity,
            "identity: {}",
            v.name
        );
        assert_eq!(lean4::is_falsum(&g), v.falsum, "falsum: {}", v.name);
    }
    let name = |s: &str| -> Name { s.split('.').map(|p| NamePart::Str(p.into())).collect() };
    let builtins = lean4::version("lean4@1").unwrap().builtins;
    for v in file.sources {
        let x = translate::Export::parse(
            &std::fs::read_to_string(root().join("vectors").join(&v.export)).unwrap(),
        )
        .unwrap();
        let fixed: BTreeMap<Name, Ref> = v
            .fixed
            .iter()
            .map(|(n, (kind, h))| {
                assert_eq!(kind, "value");
                (name(n), Ref::Value(h.parse().unwrap()))
            })
            .collect();
        let t = translate::translate_with(&x, "lean4@1", builtins, &fixed).unwrap();
        let ty = translate::declared_type(&x, &t, builtins, &name("sha256_identity")).unwrap();
        let key = lean4::identity_key_of("lean4@1", &ty).expect(&v.name);
        assert_eq!(hex(&key), v.identity_key, "identity key: {}", v.name);
        assert_eq!(
            cronch_protocol::Hash::of(&key).to_string(),
            v.identity,
            "identity: {}",
            v.name
        );
    }
}

#[cfg(all(feature = "exchange", feature = "ed25519"))]
#[derive(Deserialize)]
struct ExchangeFile {
    vectors: Vec<ExchangeVector>,
}

#[cfg(all(feature = "exchange", feature = "ed25519"))]
#[derive(Deserialize)]
struct ExchangeVector {
    name: String,
    kind: String,
    hex: String,
    valid: bool,
    request: Option<String>,
    request_hash: Option<String>,
    receiver: Option<String>,
    ruling_signed_bytes: Option<String>,
    key: Option<String>,
    term: Option<String>,
    construction: Option<String>,
    opening: Option<String>,
    error: Option<String>,
}

// The `cddl` crate cannot match a map key against a `.regexp`, so units are checked as text.
#[cfg(all(feature = "exchange", feature = "ed25519"))]
fn exchange_conforms(rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec/exchange-v1.cddl")).unwrap();
    let original = "\"price\": { + unit => amount },";
    assert!(extension.contains(original));
    let extension = extension.replace(original, "\"price\": { + tstr => amount },");
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

/// Whether the `exchange/v1` parts of `envelope`, whose encoding is `bytes`, match the
/// extension's CDDL.
#[cfg(all(feature = "exchange", feature = "ed25519"))]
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
    let part = !ours || exchange_conforms("sealed / dispute / ruling", &extension_part(bytes));
    data && part
}

#[cfg(all(feature = "exchange", feature = "ed25519"))]
#[test]
fn exchange() {
    use cronch_protocol::exchange::{self, Discard, OpenError, Ruling, Sealed};
    use cronch_protocol::{signed, Call, PublicKey};

    let open_error = |e: OpenError| match e {
        OpenError::Lock => "lock",
        OpenError::Tag => "tag",
        OpenError::Term => "term",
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
                        let receiver: PublicKey = receiver.parse().unwrap();
                        assert!(signed::verify(&envelope, &[receiver]).unwrap().is_some());
                    }
                    if let Payload::Response(r) = &envelope.payload {
                        if let Some(ruling) = Ruling::of(&r.result).unwrap() {
                            assert!(exchange::verify_ruling(&ruling), "signature: {}", v.name);
                            assert_eq!(Some(hex(&ruling.signed_bytes())), v.ruling_signed_bytes);
                        }
                    }
                } else {
                    assert_eq!(v.error.as_deref(), Some("invalid"), "{}", v.name);
                    // Requirements, the payload's kind, units, and lengths with no upper bound
                    // are beyond the CDDL.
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
                        assert_eq!(Some(hex(&c.term)), v.term, "term: {}", v.name);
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
                let got = if matches!(request.payload, Payload::Call(Call::Extension(_))) {
                    exchange::accept_ruling(&request, r).map(|_| ())
                } else {
                    exchange::accept_sealed(&request, &envelope).map(|_| ())
                };
                let got = got.map_err(|e| match e {
                    Discard::OtherGoal => "goal",
                    Discard::OtherExchange => "exchange",
                    Discard::BadSignature => "signature",
                    Discard::Mismatch(_) | Discard::Invalid(_) => "mismatch",
                });
                assert_eq!(got.err(), v.error.as_deref(), "{}", v.name);
                assert_eq!(got.is_ok(), v.valid, "{}", v.name);
            }
            "dispute" => {
                let arbiter: PublicKey = v.receiver.as_ref().unwrap().parse().unwrap();
                assert!(signed::verify(&envelope, &[arbiter]).unwrap().is_some());
                match exchange::arbitrate(&envelope, &arbiter) {
                    Some(evidence) => {
                        assert!(v.valid, "established: {}", v.name);
                        assert_eq!(Some(evidence.request.to_string()), v.request);
                        assert_eq!(Some(evidence.construction.to_string()), v.construction);
                        match evidence.opened {
                            Ok(c) => assert_eq!(Some(hex(&c.term)), v.term, "{}", v.name),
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
            kind => panic!("unknown kind {kind}: {}", v.name),
        }
    }
}

#[cfg(all(feature = "revocation", feature = "ed25519"))]
fn revocation_conforms(rule: &str, bytes: &[u8]) -> bool {
    let read = |file: &str| std::fs::read_to_string(root().join("spec").join(file)).unwrap();
    let spec = format!(
        "{}\n{}\n{}",
        cddl(rule),
        read("signed-v1.cddl"),
        read("revocation-v1.cddl")
    );
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

#[cfg(all(feature = "revocation", feature = "ed25519"))]
#[test]
fn revocation() {
    use cronch_protocol::revocation::{self, Checkpoint};
    use cronch_protocol::{Hash, Header, PublicKey};
    use serde_json::Value as Json;
    use std::collections::BTreeSet;

    let text = std::fs::read_to_string(root().join("vectors/revocation-v1.json")).unwrap();
    let file: Json = serde_json::from_str(&text).unwrap();
    let s = |v: &Json, key: &str| v[key].as_str().unwrap().to_string();
    let n = |v: &Json, key: &str| v[key].as_u64().unwrap();
    let digest = |h: &Json| -> [u8; 32] { unhex(h.as_str().unwrap()).try_into().unwrap() };
    let digests =
        |v: &Json| -> Vec<[u8; 32]> { v.as_array().unwrap().iter().map(digest).collect() };
    // CDDL cannot express these: each is invalid only by a rule in revocation-v1.md.
    let beyond_cddl = [
        "a signature that does not verify",
        "a signature over the encoding without the prefix",
        "a signature with the prefix of signed/v1",
        "keys out of canonical order",
        "an entries whose end is its start",
        "an inclusion whose index is its size",
        "a consistency whose first is more than its second",
        "an unknown log, with a detail",
        "out of range, with a detail",
        "evidence whose inclusion proof does not verify",
        "evidence naming a size with no checkpoint",
        "evidence with no checkpoint of its log",
        "two checkpoints of the same log",
        "a checkpoint that is not a signed note",
        "checkpoints out of order",
        "evidence out of order",
        "the same evidence twice",
        "revocation/v1 in required",
    ];
    let mut kinds = BTreeSet::new();
    for v in file["vectors"].as_array().unwrap() {
        let name = s(v, "name");
        let valid = v["valid"].as_bool();
        kinds.insert(s(v, "kind"));
        match v["kind"].as_str().unwrap() {
            "revocation" => {
                let bytes = unhex(&s(v, "hex"));
                let got = revocation::valid(&bytes);
                assert_eq!(got.is_some(), valid.unwrap(), "{name}");
                let cddl = revocation_conforms("revocation", &bytes);
                assert_eq!(
                    cddl,
                    valid.unwrap() || beyond_cddl.contains(&name.as_str()),
                    "CDDL: {name}"
                );
                if let Some(r) = got {
                    assert_eq!(r.revoked.to_string(), s(v, "revoked"), "{name}");
                    assert_eq!(unhex(&s(v, "issuer")), r.issuer.0, "{name}");
                    assert_eq!(unhex(&s(v, "signed_bytes")), r.signed_bytes(), "{name}");
                    assert_eq!(r.encode(), bytes, "{name}");
                }
            }
            "log" => {
                let entries: Vec<Vec<u8>> = v["entries"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|e| unhex(e.as_str().unwrap()))
                    .collect();
                for (e, ok) in entries.iter().zip(v["valid_entries"].as_array().unwrap()) {
                    assert_eq!(revocation::valid(e).is_some(), ok.as_bool().unwrap());
                }
                let roots = digests(&v["roots"]);
                for (k, root) in roots.iter().enumerate() {
                    assert_eq!(&revocation::root(&entries[..k]), root, "root of {k}");
                }
                for p in v["inclusion"].as_array().unwrap() {
                    let (index, size) = (n(p, "index"), n(p, "size"));
                    let proof = digests(&p["proof"]);
                    let sized = &entries[..size as usize];
                    assert_eq!(
                        revocation::inclusion_proof(sized, index as usize),
                        Some(proof.clone())
                    );
                    assert!(revocation::verify_inclusion(
                        &entries[index as usize],
                        index,
                        size,
                        &proof,
                        &roots[size as usize]
                    ));
                }
                for p in v["consistency"].as_array().unwrap() {
                    let (first, second) = (n(p, "first"), n(p, "second"));
                    let proof = digests(&p["proof"]);
                    let sized = &entries[..second as usize];
                    assert_eq!(
                        revocation::consistency_proof(sized, first as usize),
                        Some(proof.clone())
                    );
                    assert!(revocation::verify_consistency(
                        first,
                        second,
                        &proof,
                        &roots[first as usize],
                        &roots[second as usize]
                    ));
                }
            }
            "inclusion" => assert!(
                !revocation::verify_inclusion(
                    &unhex(&s(v, "entry")),
                    n(v, "index"),
                    n(v, "size"),
                    &digests(&v["proof"]),
                    &digest(&v["root"])
                ),
                "{name}"
            ),
            "consistency" => assert!(
                !revocation::verify_consistency(
                    n(v, "first"),
                    n(v, "second"),
                    &digests(&v["proof"]),
                    &digest(&v["first_root"]),
                    &digest(&v["second_root"])
                ),
                "{name}"
            ),
            "checkpoint" => {
                let key = PublicKey(unhex(&s(v, "key")).try_into().unwrap());
                let got = revocation::verify_checkpoint(&s(v, "note"), &s(v, "origin"), &key);
                assert_eq!(got.is_some(), valid.unwrap(), "{name}");
                if let Some(Checkpoint { size, root, .. }) = got {
                    assert_eq!(size, n(v, "size"), "{name}");
                    assert_eq!(root, digest(&v["root"]), "{name}");
                }
            }
            "taint" => {
                let objects: Vec<Object> = v["objects"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|o| Object::decode(&unhex(o.as_str().unwrap())).unwrap())
                    .collect();
                let header = |h: &Hash| {
                    objects
                        .iter()
                        .find(|o| o.content_hash() == *h)
                        .map(|o| Header::decode(&o.header()).unwrap())
                };
                let revoked: BTreeSet<Hash> = v["revoked"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|h| h.as_str().unwrap().parse().unwrap())
                    .collect();
                let tainted: Vec<String> = objects
                    .iter()
                    .map(Object::content_hash)
                    .filter(|h| revocation::tainted(h, header, &revoked))
                    .map(|h| h.to_string())
                    .collect();
                let expected: Vec<String> = v["tainted"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|h| h.as_str().unwrap().to_string())
                    .collect();
                assert_eq!(tainted, expected, "{name}");
            }
            kind @ ("message" | "exchange") => {
                let bytes = unhex(&s(v, "hex"));
                let envelope = Envelope::decode(&bytes).unwrap();
                assert!(conforms("message", &bytes), "core CDDL: {name}");
                let got = if kind == "message" {
                    revocation::check(&envelope).map_err(|_| "invalid")
                } else {
                    let request = Envelope::decode(&unhex(&s(v, "request"))).unwrap();
                    let Payload::Response(r) = &envelope.payload else {
                        panic!("not a response: {name}")
                    };
                    revocation::accept(&request, r)
                        .map(|_| ())
                        .map_err(|_| "mismatch")
                };
                let part = revocation_part(&envelope, &bytes);
                let matches = part.as_ref().map(|(rule, data)| {
                    cbor::decode(data).is_some() && revocation_conforms(rule, data)
                });
                match got {
                    Ok(()) => {
                        assert!(valid.unwrap(), "accepted an invalid vector: {name}");
                        if kind != "message" {
                            continue;
                        }
                        assert_eq!(envelope.encode(), bytes, "re-encoded differently: {name}");
                        assert_eq!(
                            envelope.request_hash().to_string(),
                            s(v, "request_hash"),
                            "request hash: {name}"
                        );
                        assert_ne!(matches, Some(false), "doesn't match the CDDL: {name}");
                    }
                    Err(e) => {
                        assert!(!valid.unwrap(), "rejected a valid vector: {name}: {e}");
                        assert_eq!(v["error"].as_str(), Some(e), "error: {name}");
                        if kind == "message" {
                            let expected = beyond_cddl.contains(&name.as_str());
                            assert_eq!(matches.unwrap_or(true), expected, "CDDL: {name}");
                        }
                    }
                }
            }
            kind => panic!("unknown kind {kind}: {name}"),
        }
    }
    let all = [
        "checkpoint",
        "consistency",
        "exchange",
        "inclusion",
        "log",
        "message",
        "revocation",
        "taint",
    ];
    assert_eq!(kinds, all.iter().map(|k| k.to_string()).collect());
}

#[cfg(all(feature = "revocation", feature = "ed25519"))]
fn revocation_part(envelope: &Envelope, bytes: &[u8]) -> Option<(&'static str, Vec<u8>)> {
    use cronch_protocol::{revocation, Call};
    if let Some(data) = envelope.data(revocation::NAMESPACE) {
        return Some(("revocation-data", data.clone()));
    }
    let calls = "latest / entries / inclusion / consistency";
    let results = "checkpoint-result / entries-result / inclusion-result / consistency-result";
    match &envelope.payload {
        Payload::Call(Call::Extension(e)) if e.namespace() == revocation::NAMESPACE => {
            Some((calls, extension_part(bytes)))
        }
        Payload::Response(r) => match &r.result {
            Outcome::Extension(e) if e.namespace() == revocation::NAMESPACE => {
                Some((results, extension_part(bytes)))
            }
            _ => None,
        },
        _ => None,
    }
}

#[derive(Deserialize)]
struct FormVector {
    name: String,
    hex: String,
    valid: bool,
    form: Option<String>,
}

#[derive(Deserialize)]
struct FormFile {
    vectors: Vec<FormVector>,
}

#[test]
fn forms() {
    use cronch_protocol::form::{form, Form};
    let text = std::fs::read_to_string(root().join("vectors/forms.json")).unwrap();
    for v in serde_json::from_str::<FormFile>(&text).unwrap().vectors {
        match form(&unhex(&v.hex)) {
            Ok(Form::Text) => assert!(v.valid && v.form.is_none(), "{}", v.name),
            Ok(Form::Typed { name, .. }) => {
                assert!(v.valid && v.form == Some(name), "{}", v.name)
            }
            Err(_) => assert!(!v.valid, "accepted an invalid vector: {}", v.name),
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
        assert_eq!(d.spec_lang, "effects@1", "{}", v.name);
        assert!(d.context.is_empty(), "{}", v.name);
        let hash = Object::Definition(d.clone()).content_hash();
        assert_eq!(hash.to_string(), v.content_hash, "{}", v.name);
        let Some(cbor::Value::Map(body)) = cbor::decode(&d.body) else {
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
