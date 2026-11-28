//! The `execution/v1` vectors.

use super::{b, hex, lean_goal, mh, named, nonce, t, u, unhex, Json};
use cronch_protocol::cbor::Value;
use cronch_protocol::execution::{self, Perform, Receipt};
use cronch_protocol::{signed, Call, Construction, Definition, Envelope, Extension, Failure};
use cronch_protocol::{Holes, Object, Outcome, Payload, PublicKey, Reason, Response};
use serde_json::json;
use std::collections::BTreeSet;

/// The private keys of <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>, tests 1 and 2: the
/// requester's and the executor's.
const REQUESTER: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const EXECUTOR: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";

fn secret(hex: &str) -> [u8; 32] {
    unhex(hex).try_into().unwrap()
}

fn executor_key() -> PublicKey {
    signed::public_key(&secret(EXECUTOR))
}

/// A call, signed by the requester for the executor, with `signed/v1` critical if `critical`.
fn signed_call(call: Call, critical: bool) -> Envelope {
    let mut envelope = Envelope::new(nonce(), Payload::Call(call));
    signed::sign(
        &mut envelope,
        &secret(REQUESTER),
        Some(executor_key()),
        critical,
    );
    envelope
}

fn respond(request: &Envelope, result: Outcome) -> Envelope {
    Envelope::new(
        (16u8..32).collect(),
        Payload::Response(Response {
            request: request.request_hash(),
            result,
        }),
    )
}

fn effect_signature() -> Definition {
    Definition {
        spec_lang: "effect-sig@1".into(),
        body: b"sendEmail : Email -> Unit".to_vec(),
        context: BTreeSet::new(),
    }
}

fn perform(key: &[u8]) -> Perform {
    Perform::new(
        effect_signature().content_hash(),
        "sendEmail".into(),
        b"to: ops@example.com".to_vec(),
        b"capability: sendEmail to ops@example.com, once".to_vec(),
        key.to_vec(),
    )
    .unwrap()
}

/// A perform call with these fields, which need not be valid.
fn perform_with(fields: Vec<(&str, Value)>) -> Call {
    let fields = fields
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    Call::Extension(Extension::new(execution::PERFORM, fields).unwrap())
}

fn perform_fields() -> Vec<(&'static str, Value)> {
    vec![
        ("effect_signature", mh(&effect_signature().content_hash())),
        ("operation", t("sendEmail")),
        ("args", b(b"to: ops@example.com")),
        ("capability", b(b"capability")),
        ("idempotency_key", b(&[0x11; 16])),
    ]
}

fn replace(
    mut fields: Vec<(&'static str, Value)>,
    key: &'static str,
    value: Option<Value>,
) -> Vec<(&'static str, Value)> {
    fields.retain(|(k, _)| *k != key);
    fields.extend(value.map(|v| (key, v)));
    fields
}

fn receipt(request: &Envelope, attestation: Option<&[u8]>) -> Receipt {
    execution::sign_receipt(
        &secret(EXECUTOR),
        request.request_hash(),
        b"sent: message 1234".to_vec(),
        1_795_000_000_000,
        attestation.map(<[u8]>::to_vec),
    )
    .unwrap()
}

/// A result of type `execution/v1:receipt` with these fields, which need not be valid.
fn receipt_with(fields: Vec<(&str, Value)>) -> Outcome {
    let fields = fields
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    Outcome::Extension(Extension::new(execution::RECEIPT, fields).unwrap())
}

fn receipt_fields(r: &Receipt) -> Vec<(&'static str, Value)> {
    vec![
        ("request", mh(r.request())),
        ("response", b(r.response())),
        ("executor", b(&r.executor().0)),
        ("performed_at_ms", u(r.performed_at_ms())),
        ("signature", b(r.signature())),
    ]
}

pub fn vectors() -> Json {
    let key = [0x11u8; 16];
    let call = signed_call(perform(&key).to_call(), true);
    let earlier = signed_call(perform(&key).to_call(), true);
    let earlier = {
        // The same perform, sent before with another nonce.
        let mut e = earlier;
        e.nonce = vec![0x22; 16];
        signed::sign(&mut e, &secret(REQUESTER), Some(executor_key()), true);
        e
    };
    let plain = receipt(&call, None);
    let attested = receipt(&call, Some(b"attestation of executor build 42"));
    let denied = Failure {
        reason: Reason::Extension(execution::DENIED.into()),
        detail: Some(b"the capability does not cover this recipient".to_vec()),
    };
    let valid = vec![
        ("a perform, signed for its executor", call.clone(), true),
        ("a receipt", respond(&call, plain.to_outcome()), false),
        (
            "a receipt with an attestation",
            respond(&call, attested.to_outcome()),
            false,
        ),
        (
            "denied",
            respond(&call, Outcome::Failure(denied.clone())),
            false,
        ),
    ];

    let invalid: Vec<(&str, Envelope)> = vec![
        (
            "a perform whose signature is not critical",
            signed_call(perform(&key).to_call(), false),
        ),
        (
            "an unsigned perform",
            Envelope::new(nonce(), Payload::Call(perform(&key).to_call())),
        ),
        (
            "a perform with an empty operation",
            signed_call(
                perform_with(replace(perform_fields(), "operation", Some(t("")))),
                true,
            ),
        ),
        (
            "a perform with a 15-byte idempotency key",
            signed_call(
                perform_with(replace(
                    perform_fields(),
                    "idempotency_key",
                    Some(b(&[1; 15])),
                )),
                true,
            ),
        ),
        (
            "a perform without a capability",
            signed_call(
                perform_with(replace(perform_fields(), "capability", None)),
                true,
            ),
        ),
        (
            "a perform whose effect signature is a name",
            signed_call(
                perform_with(replace(
                    perform_fields(),
                    "effect_signature",
                    Some(t("email")),
                )),
                true,
            ),
        ),
        (
            "a perform with an undefined key",
            signed_call(
                perform_with(replace(perform_fields(), "executor", Some(b(&[0; 32])))),
                true,
            ),
        ),
        (
            "an execution/v1 call that this document does not define",
            signed_call(
                Call::Extension(
                    Extension::new("execution/v1:run", vec![("plan".into(), b(b"p"))]).unwrap(),
                ),
                true,
            ),
        ),
        (
            "a receipt with an empty attestation",
            respond(
                &call,
                receipt_with(replace(receipt_fields(&plain), "attestation", Some(b(b"")))),
            ),
        ),
        (
            "a receipt whose executor is 31 bytes",
            respond(
                &call,
                receipt_with(replace(
                    receipt_fields(&plain),
                    "executor",
                    Some(b(&[1; 31])),
                )),
            ),
        ),
        (
            "a receipt whose signature is 63 bytes",
            respond(
                &call,
                receipt_with(replace(
                    receipt_fields(&plain),
                    "signature",
                    Some(b(&[1; 63])),
                )),
            ),
        ),
        (
            "a receipt whose time is text",
            respond(
                &call,
                receipt_with(replace(
                    receipt_fields(&plain),
                    "performed_at_ms",
                    Some(t("2026-11-18T00:00:00Z")),
                )),
            ),
        ),
        (
            "a receipt without a response",
            respond(
                &call,
                receipt_with(replace(receipt_fields(&plain), "response", None)),
            ),
        ),
        (
            "an execution/v1 result that this document does not define",
            respond(
                &call,
                Outcome::Extension(Extension::new("execution/v1:done", vec![]).unwrap()),
            ),
        ),
    ];

    let forged = {
        let mut fields = receipt_fields(&plain);
        fields = replace(fields, "response", Some(b(b"sent: message 9999")));
        receipt_with(fields)
    };
    let solve = Envelope::new(nonce(), Payload::Call(Call::Solve(lean_goal())));
    let other = receipt(&solve, None);
    let construction = Object::Construction(Construction {
        goal: named("a goal"),
        term: b"t".to_vec(),
        holes: Holes::new(),
        deps: BTreeSet::new(),
    });
    let exchanges: Vec<(&str, &Envelope, Envelope, Vec<_>, Option<&str>)> = vec![
        (
            "a receipt",
            &call,
            respond(&call, plain.to_outcome()),
            vec![],
            None,
        ),
        (
            "the receipt of an earlier perform with the same idempotency key",
            &call,
            respond(&call, receipt(&earlier, None).to_outcome()),
            vec![earlier.request_hash()],
            None,
        ),
        (
            "a failure",
            &call,
            respond(&call, Outcome::Failure(denied)),
            vec![],
            None,
        ),
        (
            "the receipt of an earlier perform the requester did not send",
            &call,
            respond(&call, receipt(&earlier, None).to_outcome()),
            vec![],
            Some("request"),
        ),
        (
            "the receipt of another call",
            &call,
            respond(&call, other.to_outcome()),
            vec![],
            Some("request"),
        ),
        (
            "a receipt whose response was altered after signing",
            &call,
            respond(&call, forged),
            vec![],
            Some("signature"),
        ),
        (
            "a receipt for a solve",
            &solve,
            respond(&solve, receipt(&solve, None).to_outcome()),
            vec![],
            Some("mismatch"),
        ),
        (
            "a construction for a perform",
            &call,
            respond(&call, Outcome::Object(construction)),
            vec![],
            Some("mismatch"),
        ),
    ];

    let receiver = executor_key().to_string();
    let mut out = Vec::new();
    for (name, envelope, is_call) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(decoded, envelope, "{name}");
        execution::check(&decoded).unwrap();
        let mut v = json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        });
        if is_call {
            assert!(signed::verify(&decoded, &[executor_key()])
                .unwrap()
                .is_some());
            v["receiver"] = json!(receiver);
        }
        if let Payload::Response(r) = &decoded.payload {
            if let Some(receipt) = Receipt::of(&r.result).unwrap() {
                assert!(execution::verify_receipt(&receipt), "{name}");
                v["receipt_signed_bytes"] = json!(hex(&receipt.signed_bytes()));
                v["secret_key"] = json!(EXECUTOR);
            }
        }
        out.push(v);
    }
    for (name, envelope) in invalid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(execution::check(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "message", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    for (name, request, response, earlier, error) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let got = execution::accept(request, r, &earlier);
        let kind = got.as_ref().err().map(|e| match e {
            execution::Discard::OtherRequest => "request",
            execution::Discard::BadSignature => "signature",
            _ => "mismatch",
        });
        assert_eq!(kind, error, "{name}: {got:?}");
        let mut v = json!({
            "name": name,
            "kind": "exchange",
            "request": hex(&request.encode()),
            "hex": hex(&response.encode()),
            "valid": error.is_none(),
            "earlier": earlier.iter().map(|h| h.to_string()).collect::<Vec<_>>(),
        });
        if let Some(error) = error {
            v["error"] = json!(error);
        }
        out.push(v);
    }
    json!({
        "description": "The execution/v1 extension. Every vector is a valid envelope under the core. A vector of kind `message` is a perform or a response to one: for a valid vector, it decodes, re-encodes to the same bytes, and has the request hash `request_hash`; a perform's signed/v1 signature verifies for the receiver whose key is `receiver`; and a receipt's signed bytes are `receipt_signed_bytes`, its signature verifies under its `executor`, and signing those bytes with `secret_key`, the private key of RFC 8032, Section 7.1, test 2, produces it. For an invalid vector of kind `message`, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the perform or other call in `request`, sent by a requester that has earlier sent performs with the same idempotency key whose request hashes are `earlier`: for a valid vector, the requester accepts it; for an invalid vector, it MUST discard it, and `error` is `mismatch` if the core or this extension does not permit the result for the call, `request` if the receipt names a request other than these, and `signature` if the receipt's signature does not verify.",
        "vectors": out,
    })
}
