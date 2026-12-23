use super::{
    arr, b, effect_signature, example_goal, hex, item, m, mh, nonce, program, respond, secret_json,
    secret_key, signatures, t, u, Json,
};
use cronch_protocol::cbor::Value;
use cronch_protocol::effects::{self, End, Entry, Grant, Outcome, Permission, Run, TreeHead};
use cronch_protocol::execution;
use cronch_protocol::{
    signed, Call, Envelope, Extension, Failure, Hash, Key, Object, Payload, Solve,
};
use cronch_protocol::{Outcome as Result_, Reason, SecretKey};
use serde_json::json;
use std::collections::BTreeMap;

/// RFC 8032's test keys 1, 2 and 3: <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>.
const PRINCIPAL: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const RUNNER: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";
const EXECUTOR: &str = "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7";

const URL: &str = "https://example.com/";
const PAGE: &str = "<p>Example Domain</p>";

fn secret(hex: &str) -> SecretKey {
    secret_key(Some(hex), None)
}

fn key(hex: &str) -> Key {
    signed::public_key(&secret(hex))
}

fn getter() -> Hash {
    Object::Construction(program("get the page at the input, and halt with it")).content_hash()
}

fn http() -> Hash {
    signatures::signature("http").content_hash()
}

fn grant() -> Grant {
    let permission = Permission::new(http(), vec!["get".into()], key(EXECUTOR), None).unwrap();
    Grant::new(vec![permission]).unwrap()
}

fn run() -> Run {
    Run::new(getter(), t(URL), grant())
}

fn signed_call(call: Call, required: bool) -> Envelope {
    let mut envelope = Envelope::new(nonce(), Payload::Call(call));
    signed::sign(
        &mut envelope,
        &secret(PRINCIPAL),
        Some(key(RUNNER)),
        required,
    )
    .unwrap();
    envelope
}

fn run_with(fields: Vec<(&str, Value)>) -> Call {
    let fields = fields
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    Call::Extension(Extension::new(effects::RUN, fields).unwrap())
}

fn permission_value(signature: &Hash, operations: &[&str]) -> Value {
    m(vec![
        ("signature", mh(signature)),
        ("operations", arr(operations.iter().map(|o| t(o)).collect())),
        ("executor", item(&key(EXECUTOR).encode())),
    ])
}

fn run_fields(grant: Value) -> Vec<(&'static str, Value)> {
    vec![
        ("program", mh(&getter())),
        ("input", t(URL)),
        ("grant", grant),
    ]
}

fn denied() -> Failure {
    Failure {
        reason: Reason::Extension(effects::DENIED.into()),
        detail: Some(b"the grant does not permit http.post".to_vec()),
    }
}

/// The transcript of the getter's run on `URL`, where the executor answered `PAGE`.
fn halted_transcript(request: &Envelope) -> Vec<Entry> {
    let perform = execution::Perform::new(
        http(),
        "get".into(),
        URL.as_bytes().to_vec(),
        vec![],
        vec![0x44; 16],
    )
    .unwrap()
    .envelope(nonce(), &secret(RUNNER), key(EXECUTOR))
    .unwrap();
    let receipt = execution::sign_receipt(
        &secret(EXECUTOR),
        perform.request_hash(),
        PAGE.as_bytes().to_vec(),
        1_795_000_000_000,
        None,
        vec![],
    )
    .unwrap();
    vec![
        Entry::Started {
            run: request.request_hash(),
            program: getter(),
            input: t(URL),
        },
        Entry::Requested {
            signature: http(),
            operation: "get".into(),
            args: t(URL),
        },
        Entry::Answered {
            response: t(PAGE),
            receipt: Some(Box::new(receipt)),
        },
        Entry::Halted { result: t(PAGE) },
    ]
}

/// The transcript of a run of another program, which requested an operation its grant does not
/// permit, and which the runner stopped.
fn stopped_transcript(request: &Envelope) -> Vec<Entry> {
    vec![
        Entry::Started {
            run: request.request_hash(),
            program: getter(),
            input: t(URL),
        },
        Entry::Stopped { reason: denied() },
    ]
}

fn spent(steps: u64, requests: u64) -> BTreeMap<String, u64> {
    BTreeMap::from([
        ("effects/v1:requests".to_string(), requests),
        ("effects/v1:steps".to_string(), steps),
    ])
}

fn outcome(request: &Envelope, program: Hash, end: End, entries: &[Entry]) -> Outcome {
    effects::sign_outcome(
        &secret(RUNNER),
        request.request_hash(),
        program,
        end,
        TreeHead::of_transcript(entries),
        spent(2, 1),
    )
    .unwrap()
}

fn outcome_with(fields: Vec<(&str, Value)>) -> Result_ {
    let fields = fields
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    Result_::Extension(Extension::new(effects::OUTCOME, fields).unwrap())
}

fn outcome_fields(o: &Outcome) -> Vec<(&'static str, Value)> {
    vec![
        ("request", mh(o.request())),
        ("program", mh(o.program())),
        ("end", m(vec![("result", t(PAGE))])),
        (
            "transcript",
            m(vec![
                ("size", u(o.transcript().size)),
                ("root", b(&o.transcript().root)),
            ]),
        ),
        (
            "spent",
            m(vec![
                ("effects/v1:steps", u(2)),
                ("effects/v1:requests", u(1)),
            ]),
        ),
        ("runner", item(&o.runner().encode())),
        ("signature", item(&o.signature().encode())),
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

/// The leaves of the Merkle tree tests of Certificate Transparency's reference implementation,
/// <https://github.com/google/certificate-transparency/blob/master/cpp/merkletree/merkle_tree_test.cc>.
const TREE_LEAVES: [&str; 8] = [
    "",
    "00",
    "10",
    "2021",
    "3031",
    "40414243",
    "5051525354555657",
    "606162636465666768696a6b6c6d6e6f",
];

/// The roots that the same tests expect for the first 1 to 8 of those leaves.
const TREE_ROOTS: [&str; 8] = [
    "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
    "fac54203e7cc696cf0dfcb42c92a1d9dbaf70ad9e621f4bd8d98662f00e3c125",
    "aeb6bcfe274b70a14fb067a5e5578264db0fa9b51af5e0ba159158f329e06e77",
    "d37ee418976dd95753c1c73862b9398fa2a2cf9b4ff0fdfe8b30cd95209614b7",
    "4e3bbb1f7b478dcfe71fb631631519a3bca12c9aefca1612bfce4c13a86264d4",
    "76e67dadbcdf1e10e1b74ddc608abd2f98dfb16fbce75277b5232a127f2087ef",
    "ddb89be403809e325750d3d263cd78929c2942b7942a34b77e122c9594a74c8c",
    "5dc9da79a70659a9ad559cb701ded9a2ab9d823aad2f4960cfe370eff4604328",
];

fn tree_vectors() -> Vec<Json> {
    let leaves: Vec<Vec<u8>> = TREE_LEAVES.iter().map(|l| super::unhex(l)).collect();
    let empty = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    (0..=leaves.len())
        .map(|n| {
            let head = TreeHead::of(&leaves[..n]);
            let expected = if n == 0 { empty } else { TREE_ROOTS[n - 1] };
            assert_eq!(hex(&head.root), expected, "tree of {n} leaves");
            json!({
                "name": format!("the Merkle tree of the first {n} test leaves"),
                "kind": "tree",
                "leaves": leaves[..n].iter().map(|l| hex(l)).collect::<Vec<_>>(),
                "valid": true,
                "head": { "size": n, "root": expected },
            })
        })
        .collect()
}

fn transcript_vector(name: &str, entries: &[Entry]) -> Json {
    let encodings: Vec<Vec<u8>> = entries.iter().map(Entry::encode).collect();
    for e in &encodings {
        assert_eq!(&Entry::decode(e).unwrap().encode(), e, "{name}");
    }
    let head = TreeHead::of_transcript(entries);
    json!({
        "name": name,
        "kind": "transcript",
        "entries": encodings.iter().map(|e| hex(e)).collect::<Vec<_>>(),
        "valid": true,
        "head": { "size": head.size, "root": hex(&head.root) },
    })
}

fn invalid_entry_vector(name: &str, entry: Value) -> Json {
    let encoding = cronch_protocol::cbor::encode(&entry);
    assert!(Entry::decode(&encoding).is_err(), "accepted: {name}");
    json!({
        "name": name,
        "kind": "transcript",
        "entries": [hex(&encoding)],
        "valid": false,
        "error": "invalid",
    })
}

pub fn vectors() -> Json {
    let call = run()
        .envelope(nonce(), &secret(PRINCIPAL), key(RUNNER))
        .unwrap();
    let halted_entries = halted_transcript(&call);
    let stopped_entries = stopped_transcript(&call);
    let halted = outcome(&call, getter(), End::Result(t(PAGE)), &halted_entries);
    let stopped = outcome(&call, getter(), End::Stopped(denied()), &stopped_entries);

    let valid = vec![
        ("a run, signed for its runner", call.clone(), true),
        (
            "an outcome: the program halted",
            respond(call.request_hash(), halted.to_outcome()),
            false,
        ),
        (
            "an outcome: the runner stopped the run",
            respond(call.request_hash(), stopped.to_outcome()),
            false,
        ),
        (
            "denied",
            respond(call.request_hash(), Result_::Failure(denied())),
            false,
        ),
    ];

    let (first, second) = {
        let mut pair = [http(), effect_signature().content_hash()];
        pair.sort();
        (pair[0], pair[1])
    };
    let halted_fields = outcome_fields(&halted);
    let invalid: Vec<(&str, Envelope)> = vec![
        (
            "a run whose signature is not required",
            signed_call(run().to_call(), false),
        ),
        (
            "an unsigned run",
            Envelope::new(nonce(), Payload::Call(run().to_call())),
        ),
        (
            "a run without a grant",
            signed_call(
                run_with(replace(run_fields(arr(vec![])), "grant", None)),
                true,
            ),
        ),
        (
            "a run whose grant is out of order",
            signed_call(
                run_with(run_fields(arr(vec![
                    permission_value(&second, &["get"]),
                    permission_value(&first, &["get"]),
                ]))),
                true,
            ),
        ),
        (
            "a run whose grant names one signature twice",
            signed_call(
                run_with(run_fields(arr(vec![
                    permission_value(&first, &["get"]),
                    permission_value(&first, &["head"]),
                ]))),
                true,
            ),
        ),
        (
            "a run with a permission of no operations",
            signed_call(
                run_with(run_fields(arr(vec![permission_value(&http(), &[])]))),
                true,
            ),
        ),
        (
            "a run with a permission whose operations are out of order",
            signed_call(
                run_with(run_fields(arr(vec![permission_value(
                    &http(),
                    &["head", "get"],
                )]))),
                true,
            ),
        ),
        (
            "a run with an operation name in capitals",
            signed_call(
                run_with(run_fields(arr(vec![permission_value(&http(), &["GET"])]))),
                true,
            ),
        ),
        (
            "an effects/v1 call that this document does not define",
            signed_call(
                Call::Extension(
                    Extension::new(
                        "effects/v1:resume",
                        run_fields(arr(vec![]))
                            .into_iter()
                            .map(|(k, v)| (k.to_string(), v))
                            .collect(),
                    )
                    .unwrap(),
                ),
                true,
            ),
        ),
        (
            "an outcome whose end is both a result and stopped",
            respond(
                call.request_hash(),
                outcome_with(replace(
                    halted_fields_clone(&halted_fields),
                    "end",
                    Some(m(vec![
                        ("result", t(PAGE)),
                        (
                            "stopped",
                            item(&cronch_protocol::cbor::encode(&failure_value())),
                        ),
                    ])),
                )),
            ),
        ),
        (
            "an outcome whose end is empty",
            respond(
                call.request_hash(),
                outcome_with(replace(
                    halted_fields_clone(&halted_fields),
                    "end",
                    Some(m(vec![])),
                )),
            ),
        ),
        (
            "an outcome whose transcript root is 31 bytes",
            respond(
                call.request_hash(),
                outcome_with(replace(
                    halted_fields_clone(&halted_fields),
                    "transcript",
                    Some(m(vec![("size", u(4)), ("root", b(&[0; 31]))])),
                )),
            ),
        ),
        (
            "an outcome without a transcript",
            respond(
                call.request_hash(),
                outcome_with(replace(
                    halted_fields_clone(&halted_fields),
                    "transcript",
                    None,
                )),
            ),
        ),
        (
            "an outcome spent in a bare unit",
            respond(
                call.request_hash(),
                outcome_with(replace(
                    halted_fields_clone(&halted_fields),
                    "spent",
                    Some(m(vec![("steps", u(2))])),
                )),
            ),
        ),
        (
            "an effects/v1 result that this document does not define",
            respond(
                call.request_hash(),
                Result_::Extension(
                    Extension::new(
                        "effects/v1:progress",
                        halted_fields_clone(&halted_fields)
                            .into_iter()
                            .map(|(k, v)| (k.to_string(), v))
                            .collect(),
                    )
                    .unwrap(),
                ),
            ),
        ),
    ];

    let other_call = run()
        .envelope(vec![0x22; 16], &secret(PRINCIPAL), key(RUNNER))
        .unwrap();
    let other_program = Object::Construction(program("get the page twice")).content_hash();
    let forged = outcome_with(replace(
        halted_fields_clone(&halted_fields),
        "end",
        Some(m(vec![("result", t("<p>Forged</p>"))])),
    ));
    let solve = Envelope::new(
        nonce(),
        Payload::Call(Call::Solve(Solve::new(example_goal()))),
    );
    let exchanges: Vec<(&str, &Envelope, Envelope, Option<&str>)> = vec![
        (
            "an outcome",
            &call,
            respond(call.request_hash(), halted.to_outcome()),
            None,
        ),
        (
            "a failure",
            &call,
            respond(call.request_hash(), Result_::Failure(denied())),
            None,
        ),
        (
            "the outcome of another run",
            &call,
            respond(
                call.request_hash(),
                outcome(&other_call, getter(), End::Result(t(PAGE)), &halted_entries).to_outcome(),
            ),
            Some("request"),
        ),
        (
            "the outcome of another program",
            &call,
            respond(
                call.request_hash(),
                outcome(&call, other_program, End::Result(t(PAGE)), &halted_entries).to_outcome(),
            ),
            Some("program"),
        ),
        (
            "an outcome whose result was altered after signing",
            &call,
            respond(call.request_hash(), forged),
            Some("signature"),
        ),
        (
            "an outcome for a solve",
            &solve,
            respond(
                solve.request_hash(),
                outcome(&solve, getter(), End::Result(t(PAGE)), &halted_entries).to_outcome(),
            ),
            Some("mismatch"),
        ),
    ];

    let receiver = key(RUNNER).to_string();
    let mut out = Vec::new();
    for (name, envelope, is_call) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(decoded, envelope, "{name}");
        effects::check(&decoded).unwrap();
        let mut v = json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        });
        if is_call {
            assert!(signed::verify(&decoded, &[key(RUNNER)]).unwrap().is_some());
            v["receiver"] = json!(receiver);
        }
        if let Payload::Response(r) = &decoded.payload {
            if let Some(outcome) = Outcome::of(&r.result).unwrap() {
                assert!(effects::verify_outcome(&outcome), "{name}");
                v["outcome_signed_bytes"] = json!(hex(&outcome.signed_bytes()));
                v["secret_key"] = secret_json(&secret(RUNNER));
            }
        }
        out.push(v);
    }
    for (name, envelope) in invalid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(effects::check(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "message", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    for (name, request, response, error) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let got = effects::accept(request, r);
        let kind = got.as_ref().err().map(|e| match e {
            effects::Discard::OtherRequest => "request",
            effects::Discard::OtherProgram => "program",
            effects::Discard::BadSignature => "signature",
            _ => "mismatch",
        });
        assert_eq!(kind, error, "{name}: {got:?}");
        let mut v = json!({
            "name": name,
            "kind": "exchange",
            "request": hex(&request.encode()),
            "hex": hex(&response.encode()),
            "valid": error.is_none(),
        });
        if let Some(error) = error {
            v["error"] = json!(error);
        }
        out.push(v);
    }
    let halted_vector = transcript_vector(
        "the transcript of the outcome whose program halted",
        &halted_entries,
    );
    assert_eq!(
        halted_vector["head"]["root"],
        json!(hex(&halted.transcript().root))
    );
    out.push(halted_vector);
    out.push(transcript_vector(
        "the transcript of the outcome whose run the runner stopped",
        &stopped_entries,
    ));
    out.push(invalid_entry_vector(
        "an entry of a type this document does not define",
        m(vec![
            ("type", t("effects/v1:resumed")),
            ("response", t(PAGE)),
        ]),
    ));
    out.push(invalid_entry_vector(
        "a requested entry whose signature is text",
        m(vec![
            ("type", t(effects::REQUESTED)),
            ("signature", t(&http().to_string())),
            ("operation", t("get")),
            ("args", t(URL)),
        ]),
    ));
    out.push(invalid_entry_vector(
        "an answered entry whose receipt is not a receipt",
        m(vec![
            ("type", t(effects::ANSWERED)),
            ("response", t(PAGE)),
            ("receipt", t("signed: the executor")),
        ]),
    ));
    out.extend(tree_vectors());
    json!({
        "description": "The effects/v1 extension. A vector of kind `message` is a valid envelope under the core, a run or a response to one: for a valid vector, it decodes, re-encodes to the same bytes, and has the request hash `request_hash`; a run's signed/v1 signature verifies for the receiver whose key is `receiver`; and an outcome's signed bytes are `outcome_signed_bytes`, its signature verifies under its `runner`, and signing those bytes with `secret_key`, the private key of RFC 8032, Section 7.1, test 2, produces it. For an invalid vector of kind `message`, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the run or other call in `request`: for a valid vector, the requester accepts it; for an invalid vector, it MUST discard it, and `error` is `mismatch` if the core or this extension does not permit the result for the call, `request` if the outcome names another request, `program` if it names another program, and `signature` if its signature does not verify. A vector of kind `transcript` lists the encodings of a transcript's entries in `entries`: for a valid vector, each matches the rule `entry`, and `head` is the transcript's head, its size and its Merkle tree hash in hex; for an invalid vector, an entry does not match the rule, and `error` is `invalid`. The first is the transcript whose head the first outcome carries. A vector of kind `tree` gives the head of the Merkle tree hash of RFC 9162, Section 2.1.1, over the bytes in `leaves`, which are those of the Merkle tree tests of Certificate Transparency's reference implementation, with the roots those tests expect.",
        "vectors": out,
    })
}

fn halted_fields_clone(fields: &[(&'static str, Value)]) -> Vec<(&'static str, Value)> {
    fields
        .iter()
        .map(|(k, v)| (*k, item(&cronch_protocol::cbor::encode(v))))
        .collect()
}

fn failure_value() -> Value {
    m(vec![("type", t("failure")), ("reason", t(effects::DENIED))])
}
