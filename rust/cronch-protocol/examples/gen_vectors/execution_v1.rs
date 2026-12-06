use super::{
    b, effect_signature, hex, item, lean_goal, mh, named, nonce, respond, secret_json, secret_key,
    t, u, Json,
};
use cronch_protocol::cbor::Value;
use cronch_protocol::execution::{self, Perform, Receipt};
use cronch_protocol::{signed, Call, Construction, Envelope, Extension, Failure};
use cronch_protocol::{Holes, Key, Object, Outcome, Payload, Reason, SecretKey};
use serde_json::json;
use std::collections::BTreeSet;

/// RFC 8032's test keys 1, 2 and 3: <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>.
const REQUESTER: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const EXECUTOR: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";
const SUBCONTRACTOR: &str = "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7";

fn secret(hex: &str) -> SecretKey {
    secret_key(Some(hex), None)
}

fn executor_key() -> Key {
    signed::public_key(&secret(EXECUTOR))
}

fn signed_call(call: Call, required: bool) -> Envelope {
    let mut envelope = Envelope::new(nonce(), Payload::Call(call));
    signed::sign(
        &mut envelope,
        &secret(REQUESTER),
        Some(executor_key()),
        required,
    )
    .unwrap();
    envelope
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
        vec![],
    )
    .unwrap()
}

/// The executor's receipt for `request`, which it performed by subcontracting it, relying on
/// `inner`.
fn subcontracted(request: &Envelope, inner: Receipt) -> Receipt {
    execution::sign_receipt(
        &secret(EXECUTOR),
        request.request_hash(),
        inner.response().to_vec(),
        1_795_000_000_100,
        None,
        vec![inner],
    )
    .unwrap()
}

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
        ("executor", item(&r.executor().encode())),
        ("performed_at_ms", u(r.performed_at_ms())),
        ("signature", item(&r.signature().encode())),
    ]
}

pub fn vectors() -> Json {
    let key = [0x11u8; 16];
    let call = perform(&key)
        .envelope(nonce(), &secret(REQUESTER), executor_key())
        .unwrap();
    let earlier = perform(&key)
        .envelope(vec![0x22; 16], &secret(REQUESTER), executor_key())
        .unwrap();
    let plain = receipt(&call, None);
    let attested = receipt(&call, Some(b"attestation of executor build 42"));
    // The executor subcontracts the call: it sends a perform of its own, signed with its key and
    // with an idempotency key of its own, and the subcontractor answers it.
    let subcontractor = signed::public_key(&secret(SUBCONTRACTOR));
    let inner_call = perform(&[0x33; 16])
        .envelope(nonce(), &secret(EXECUTOR), subcontractor)
        .unwrap();
    let inner = execution::sign_receipt(
        &secret(SUBCONTRACTOR),
        inner_call.request_hash(),
        b"sent: message 1234".to_vec(),
        1_795_000_000_000,
        None,
        vec![],
    )
    .unwrap();
    let relied = subcontracted(&call, inner.clone());
    let altered = Receipt::new(
        *inner.request(),
        b"sent: message 9999".to_vec(),
        *inner.executor(),
        inner.performed_at_ms(),
        None,
        vec![],
        *inner.signature(),
    )
    .unwrap();
    let relied_on_altered = subcontracted(&call, altered);
    let denied = Failure {
        reason: Reason::Extension(execution::DENIED.into()),
        detail: Some(b"the capability does not cover this recipient".to_vec()),
    };
    let valid = vec![
        ("a perform, signed for its executor", call.clone(), true),
        (
            "a receipt",
            respond(call.request_hash(), plain.to_outcome()),
            false,
        ),
        (
            "a receipt with an attestation",
            respond(call.request_hash(), attested.to_outcome()),
            false,
        ),
        (
            "a receipt that relies on a subcontracted receipt",
            respond(call.request_hash(), relied.to_outcome()),
            false,
        ),
        (
            "denied",
            respond(call.request_hash(), Outcome::Failure(denied.clone())),
            false,
        ),
    ];

    let invalid: Vec<(&str, Envelope)> = vec![
        (
            "a perform whose signature is not required",
            signed_call(perform_with(perform_fields()), false),
        ),
        (
            "an unsigned perform",
            Envelope::new(nonce(), Payload::Call(perform_with(perform_fields()))),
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
                call.request_hash(),
                receipt_with(replace(receipt_fields(&plain), "attestation", Some(b(b"")))),
            ),
        ),
        (
            "a receipt with empty subcontracts",
            respond(
                call.request_hash(),
                receipt_with(replace(
                    receipt_fields(&plain),
                    "subcontracts",
                    Some(Value::Array(vec![])),
                )),
            ),
        ),
        (
            "a receipt whose subcontract is not a receipt",
            respond(
                call.request_hash(),
                receipt_with(replace(
                    receipt_fields(&plain),
                    "subcontracts",
                    Some(Value::Array(vec![b(inner.response())])),
                )),
            ),
        ),
        (
            "a receipt whose executor is 31 bytes",
            respond(
                call.request_hash(),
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
                call.request_hash(),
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
                call.request_hash(),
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
                call.request_hash(),
                receipt_with(replace(receipt_fields(&plain), "response", None)),
            ),
        ),
        (
            "an execution/v1 result that this document does not define",
            respond(
                call.request_hash(),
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
            respond(call.request_hash(), plain.to_outcome()),
            vec![],
            None,
        ),
        (
            "the receipt of an earlier perform with the same idempotency key",
            &call,
            respond(call.request_hash(), receipt(&earlier, None).to_outcome()),
            vec![earlier.request_hash()],
            None,
        ),
        (
            "a receipt that relies on a subcontracted receipt",
            &call,
            respond(call.request_hash(), relied.to_outcome()),
            vec![],
            None,
        ),
        (
            "a receipt that relies on a subcontracted receipt altered after its signing",
            &call,
            respond(call.request_hash(), relied_on_altered.to_outcome()),
            vec![],
            Some("signature"),
        ),
        (
            "a failure",
            &call,
            respond(call.request_hash(), Outcome::Failure(denied)),
            vec![],
            None,
        ),
        (
            "the receipt of an earlier perform the requester did not send",
            &call,
            respond(call.request_hash(), receipt(&earlier, None).to_outcome()),
            vec![],
            Some("request"),
        ),
        (
            "the receipt of another call",
            &call,
            respond(call.request_hash(), other.to_outcome()),
            vec![],
            Some("request"),
        ),
        (
            "a receipt whose response was altered after signing",
            &call,
            respond(call.request_hash(), forged),
            vec![],
            Some("signature"),
        ),
        (
            "a receipt for a solve",
            &solve,
            respond(solve.request_hash(), receipt(&solve, None).to_outcome()),
            vec![],
            Some("mismatch"),
        ),
        (
            "a construction for a perform",
            &call,
            respond(call.request_hash(), Outcome::Object(construction)),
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
                v["secret_key"] = secret_json(&secret(EXECUTOR));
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
    for (name, request, response, earlier_with_same_key, error) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let got = execution::accept(request, r, &earlier_with_same_key);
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
            "earlier": earlier_with_same_key.iter().map(|h| h.to_string()).collect::<Vec<_>>(),
        });
        if let Some(error) = error {
            v["error"] = json!(error);
        }
        out.push(v);
    }
    json!({
        "description": "The execution/v1 extension. Every vector is a valid envelope under the core. A vector of kind `message` is a perform or a response to one: for a valid vector, it decodes, re-encodes to the same bytes, and has the request hash `request_hash`; a perform's signed/v1 signature verifies for the receiver whose key is `receiver`; and a receipt's signed bytes are `receipt_signed_bytes`, its signature, and that of each receipt in its `subcontracts`, verifies under that receipt's `executor`, and signing those bytes with `secret_key`, the private key of RFC 8032, Section 7.1, test 2, produces it. For an invalid vector of kind `message`, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the perform or other call in `request`, sent by a requester that has earlier sent performs with the same idempotency key whose request hashes are `earlier`: for a valid vector, the requester accepts it; for an invalid vector, it MUST discard it, and `error` is `mismatch` if the core or this extension does not permit the result for the call, `request` if the receipt names a request other than these, and `signature` if the signature of the receipt, or of a receipt in its `subcontracts`, does not verify.",
        "vectors": out,
    })
}
