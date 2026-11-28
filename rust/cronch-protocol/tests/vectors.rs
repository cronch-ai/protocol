//! Checks this crate against the conformance vectors in `vectors/`, every valid vector against
//! `spec/core.cddl`, and its extension data against the extension's CDDL.

use cronch_protocol::{cbor, deadline, Deadline, Envelope, Error, Object};
use serde::Deserialize;
use std::path::PathBuf;

#[derive(Deserialize)]
struct File {
    vectors: Vec<Vector>,
}

#[derive(Deserialize)]
struct InclusionFile {
    vectors: Vec<InclusionVector>,
}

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

fn extension_conforms(file: &str, rule: &str, bytes: &[u8]) -> bool {
    let spec = std::fs::read_to_string(root().join("spec").join(file)).unwrap();
    cddl::validate_cbor_from_slice(&format!("root = {rule}\n{spec}"), bytes, None).is_ok()
}

#[test]
fn deadline() {
    for v in load("deadline-v1.json") {
        let envelope = Envelope::decode(&unhex(&v.hex)).unwrap();
        let data = &envelope.ext[deadline::NAMESPACE];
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
        let data = &envelope.ext[signed::NAMESPACE];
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

fn conforms_to_inclusion(rule: &str, bytes: &[u8]) -> bool {
    let extension = std::fs::read_to_string(root().join("spec/inclusion-v1.cddl")).unwrap();
    let spec = format!("{}\n{extension}", cddl(rule));
    cddl::validate_cbor_from_slice(&spec, bytes, None).is_ok()
}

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
                        match envelope.ext.get(NAMESPACE) {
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
