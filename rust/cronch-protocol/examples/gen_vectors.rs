//! Writes the conformance vectors in `vectors/` (run from `rust/`:
//! `cargo run --example gen_vectors`). The files are the source of truth: `tests/vectors.rs`
//! checks this crate against them, and they're meant for checking any other implementation.
//! Regenerate them only when the spec changes, and review the diff.

use cronch_protocol::cbor::{self, Value};
use cronch_protocol::inclusion::{self, Carried, Discard, Proof, Rejection, Request, NAMESPACE};
use cronch_protocol::{deadline, signed, Deadline, Error, Header, PublicKey, Signed};
use cronch_protocol::{Call, Construction, Definition, Envelope, Failure, Goal, Hash, Holes};
use cronch_protocol::{Object, Outcome, Payload, Reason, Response};
use curve25519_dalek::constants::{ED25519_BASEPOINT_POINT, EIGHT_TORSION};
use curve25519_dalek::{EdwardsPoint, Scalar};
use serde_json::{json, Value as Json};
use sha2::{Digest, Sha512};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

// --- Building values by hand, for vectors the typed layer cannot produce.

fn u(n: u64) -> Value {
    Value::Uint(n)
}
fn b(bytes: &[u8]) -> Value {
    Value::Bytes(bytes.to_vec())
}
fn t(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}
fn arr(items: Vec<Value>) -> Value {
    Value::Array(items)
}
/// A map in canonical key order.
fn m(entries: Vec<(&str, Value)>) -> Value {
    let mut entries: Vec<(Vec<u8>, Value)> = entries
        .into_iter()
        .map(|(k, v)| (k.as_bytes().to_vec(), v))
        .collect();
    entries.sort_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    Value::Map(entries)
}
fn mh(h: &Hash) -> Value {
    b(&h.to_multihash())
}

fn nonce() -> Vec<u8> {
    (0u8..16).collect()
}

/// Stand-in hashes, for references to objects the vectors do not include.
fn named(name: &str) -> Hash {
    Hash::of(name.as_bytes())
}

fn cbor_vectors() -> Json {
    let valid: Vec<(&str, &str)> = vec![
        ("uint 0", "00"),
        ("uint 23, the largest in the initial byte", "17"),
        ("uint 24, the smallest in one byte", "1818"),
        ("uint 255", "18ff"),
        ("uint 256, the smallest in two bytes", "190100"),
        ("uint 65535", "19ffff"),
        ("uint 65536, the smallest in four bytes", "1a00010000"),
        ("uint 2^32 - 1", "1affffffff"),
        (
            "uint 2^32, the smallest in eight bytes",
            "1b0000000100000000",
        ),
        ("uint 2^64 - 1, the largest", "1bffffffffffffffff"),
        ("empty byte string", "40"),
        ("byte string", "4401020304"),
        (
            "byte string of 24 bytes, its length in one byte",
            "5818000102030405060708090a0b0c0d0e0f1011121314151617",
        ),
        ("empty text", "60"),
        ("text, ASCII", "6161"),
        ("text, two-byte UTF-8", "62c3bc"),
        ("text, three-byte UTF-8", "63e6b0b4"),
        ("text, four-byte UTF-8", "64f09d849e"),
        ("text, U+10FFFF, the largest code point", "64f48fbfbf"),
        ("empty array", "80"),
        ("nested arrays", "8201820203"),
        ("empty map", "a0"),
        (
            "map, keys of equal length in bytewise order",
            "a2616101616202",
        ),
        ("map, shorter key before longer key", "a261620162616102"),
    ];
    let invalid: Vec<(&str, &str)> = vec![
        ("empty input", ""),
        ("trailing byte after the item", "0000"),
        ("truncated argument", "18"),
        ("truncated byte string", "4201"),
        ("truncated array", "8200"),
        ("uint 23 in one byte", "1817"),
        ("uint 255 in two bytes", "1900ff"),
        ("uint 65535 in four bytes", "1a0000ffff"),
        ("uint 2^32 - 1 in eight bytes", "1b00000000ffffffff"),
        ("length not in its shortest form", "5800"),
        ("negative integer", "20"),
        ("tag", "c000"),
        ("half-precision float", "f93c00"),
        ("false", "f4"),
        ("true", "f5"),
        ("null", "f6"),
        ("undefined", "f7"),
        ("indefinite-length byte string", "5f40ff"),
        ("indefinite-length array", "9fff"),
        ("break", "ff"),
        ("reserved additional information 28", "1c"),
        ("reserved additional information 29", "1d"),
        ("reserved additional information 30", "1e"),
        ("text, unexpected continuation byte", "6180"),
        ("text, invalid byte", "61ff"),
        ("text, overlong NUL", "62c080"),
        ("text, overlong two-byte form of U+007F", "62c1bf"),
        ("text, overlong three-byte form", "63e08080"),
        ("text, surrogate code point", "63eda080"),
        ("text, above U+10FFFF", "64f4908080"),
        ("text, truncated sequence", "61c3"),
        ("map key that is an integer", "a10000"),
        ("map key that is a byte string", "a1416100"),
        ("map keys out of order", "a2616201616102"),
        ("map key repeated", "a2616101616102"),
        ("map, longer key before shorter key", "a262616101616202"),
    ];
    let mut out: Vec<Json> = Vec::new();
    for (name, h) in valid {
        assert!(
            cbor::decode(&unhex(h)).is_some(),
            "valid vector rejected: {name}"
        );
        out.push(json!({ "name": name, "hex": h, "valid": true }));
    }
    let deepest = format!("{}00", "81".repeat(16));
    out.push(
        json!({ "name": "arrays nested 16 levels deep, the maximum", "hex": deepest, "valid": true }),
    );
    for (name, h) in invalid {
        assert!(
            cbor::decode(&unhex(h)).is_none(),
            "invalid vector accepted: {name}"
        );
        out.push(json!({ "name": name, "hex": h, "valid": false }));
    }
    let too_deep = format!("{}00", "81".repeat(17));
    out.push(json!({ "name": "arrays nested 17 levels deep", "hex": too_deep, "valid": false }));
    json!({
        "description": "The encoding profile (spec/core.md, Section 2). A valid vector decodes and re-encodes to the same bytes. An invalid vector MUST be rejected.",
        "vectors": out,
    })
}

fn lean_goal() -> Goal {
    Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: "\u{2200} (a b : Nat), a + b = b + a".as_bytes().to_vec(),
        context: BTreeSet::new(),
    }
}

fn hole(spec: &str) -> Goal {
    Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: spec.as_bytes().to_vec(),
        context: BTreeSet::new(),
    }
}

fn objects() -> Vec<(&'static str, Object)> {
    let goal = lean_goal();
    let with_context = Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: b"Sorted (mergeSort l)".to_vec(),
        context: [named("Sorted"), named("mergeSort")].into_iter().collect(),
    };
    let partial = Construction {
        goal: goal.content_hash(),
        term: b"Nat.rec ?base ?step".to_vec(),
        holes: [
            hole("\u{2200} b, 0 + b = b + 0"),
            hole("\u{2200} n b, n + b = b + n \u{2192} (n+1) + b = b + (n+1)"),
        ]
        .into_iter()
        .collect(),
        deps: BTreeSet::new(),
    };
    let complete = Construction {
        goal: goal.content_hash(),
        term: b"Nat.add_comm".to_vec(),
        holes: Holes::new(),
        deps: [named("Nat.add_comm")].into_iter().collect(),
    };
    let definition = Definition {
        spec_lang: "effect-sig@1".into(),
        body: b"readSheet : SheetId -> Rows".to_vec(),
        context: BTreeSet::new(),
    };
    let empty = Goal {
        spec_lang: "x".into(),
        spec: vec![],
        context: BTreeSet::new(),
    };
    vec![
        ("goal", Object::Goal(goal)),
        ("goal with a context, in order", Object::Goal(with_context)),
        ("goal with an empty spec", Object::Goal(empty)),
        (
            "partial construction, two holes",
            Object::Construction(partial),
        ),
        (
            "complete construction, one dependency",
            Object::Construction(complete),
        ),
        ("definition", Object::Definition(definition)),
    ]
}

/// A goal as a value, built by hand.
fn goal_value(g: &Goal) -> Value {
    m(vec![
        ("type", t("goal")),
        ("spec_lang", t(&g.spec_lang)),
        ("spec", b(&g.spec)),
        ("context", arr(g.context.iter().map(mh).collect())),
    ])
}

fn goal_fields(context: Value) -> Vec<(&'static str, Value)> {
    vec![
        ("type", t("goal")),
        ("spec_lang", t("lean4@4.35.0")),
        ("spec", b(b"True")),
        ("context", context),
    ]
}

fn without(mut fields: Vec<(&'static str, Value)>, key: &str) -> Vec<(&'static str, Value)> {
    fields.retain(|(k, _)| *k != key);
    fields
}

fn with(
    mut fields: Vec<(&'static str, Value)>,
    key: &'static str,
    value: Value,
) -> Vec<(&'static str, Value)> {
    fields.retain(|(k, _)| *k != key);
    fields.push((key, value));
    fields
}

fn invalid_objects() -> Vec<(&'static str, Value)> {
    let (lo, hi) = {
        let mut pair = [named("a"), named("b")];
        pair.sort();
        (pair[0], pair[1])
    };
    let mut wrong_code = lo.to_multihash();
    wrong_code[0] = 0x13;
    let short = &lo.to_multihash()[..33];
    let (early, late) = {
        let mut pair = [hole("p"), hole("q")];
        pair.sort_by_key(Goal::content_hash);
        let [a, b] = pair;
        (a, b)
    };
    let construction = |holes: Value| {
        m(vec![
            ("type", t("construction")),
            ("goal", mh(&lo)),
            ("term", b(b"t")),
            ("holes", holes),
            ("deps", arr(vec![])),
        ])
    };
    vec![
        (
            "context out of order",
            m(goal_fields(arr(vec![mh(&hi), mh(&lo)]))),
        ),
        (
            "context with a repeat",
            m(goal_fields(arr(vec![mh(&lo), mh(&lo)]))),
        ),
        (
            "hash with an unregistered algorithm code",
            m(goal_fields(arr(vec![b(&wrong_code)]))),
        ),
        ("hash a byte short", m(goal_fields(arr(vec![b(short)])))),
        (
            "hash as text",
            m(goal_fields(arr(vec![t(&lo.to_string())]))),
        ),
        (
            "goal without its spec",
            m(without(goal_fields(arr(vec![])), "spec")),
        ),
        (
            "goal without its type",
            m(without(goal_fields(arr(vec![])), "type")),
        ),
        (
            "goal with an undefined key",
            m(with(goal_fields(arr(vec![])), "note", t("hi"))),
        ),
        (
            "goal with an empty spec_lang",
            m(with(goal_fields(arr(vec![])), "spec_lang", t(""))),
        ),
        (
            "goal whose spec is text",
            m(with(goal_fields(arr(vec![])), "spec", t("True"))),
        ),
        (
            "unknown type",
            m(with(goal_fields(arr(vec![])), "type", t("lemma"))),
        ),
        ("not a map", arr(vec![t("goal")])),
        (
            "construction whose hole is a hash",
            construction(arr(vec![mh(&lo)])),
        ),
        (
            "construction with holes out of order",
            construction(arr(vec![goal_value(&late), goal_value(&early)])),
        ),
        (
            "construction with a repeated hole",
            construction(arr(vec![goal_value(&early), goal_value(&early)])),
        ),
        (
            "construction with a hole that is not a goal",
            construction(arr(vec![m(vec![
                ("type", t("definition")),
                ("spec_lang", t("x")),
                ("body", b(b"")),
                ("context", arr(vec![])),
            ])])),
        ),
    ]
}

fn object_vectors() -> Json {
    let mut out = Vec::new();
    for (name, object) in objects() {
        let bytes = object.encode();
        let header = object.header();
        assert_eq!(Object::decode(&bytes).as_ref(), Ok(&object));
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "header": hex(&header),
            "hash": object.content_hash().to_string(),
        }));
    }
    for (name, value) in invalid_objects() {
        let bytes = cbor::encode(&value);
        assert!(
            Object::decode(&bytes).is_err(),
            "invalid object accepted: {name}"
        );
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false }));
    }
    json!({
        "description": "Objects (spec/core.md, Sections 3 and 4). A valid vector decodes as an object and re-encodes to the same bytes; `header` is the encoding of its header, and `hash` is its content hash, the SHA-256 digest of `header`. An invalid vector is well-formed in the encoding profile but is not a valid object, and MUST be rejected.",
        "vectors": out,
    })
}

fn envelopes() -> Vec<(&'static str, Envelope)> {
    let goal = lean_goal();
    let solve = Envelope::new(nonce(), Payload::Call(Call::Solve(goal.clone())));
    let request = solve.request_hash();
    let complete = Construction {
        goal: goal.content_hash(),
        term: b"Nat.add_comm".to_vec(),
        holes: Holes::new(),
        deps: BTreeSet::new(),
    };
    let mut with_ext = Envelope::new(nonce(), Payload::Call(Call::Solve(goal.clone())));
    with_ext.ext = BTreeMap::from([
        (
            "deadline/v1".to_string(),
            cbor::encode(&m(vec![("timeout_ms", u(60_000))])),
        ),
        ("signed/v1".to_string(), vec![0xde, 0xad]),
        ("budget/v1".to_string(), vec![0x01]),
    ]);
    with_ext.critical = BTreeSet::from(["deadline/v1".to_string(), "budget/v1".to_string()]);
    let long_nonce = Envelope::new(
        vec![0xab; 64],
        Payload::Call(Call::Fetch(goal.content_hash())),
    );
    vec![
        ("solve", solve),
        (
            "fetch",
            Envelope::new(nonce(), Payload::Call(Call::Fetch(goal.content_hash()))),
        ),
        ("fetch, 64-byte nonce, the maximum", long_nonce),
        (
            "response: a construction",
            Envelope::new(
                (16u8..32).collect(),
                Payload::Response(Response {
                    request,
                    result: Outcome::Object(Object::Construction(complete)),
                }),
            ),
        ),
        (
            "response: not found",
            Envelope::new(
                (16u8..32).collect(),
                Payload::Response(Response {
                    request,
                    result: Outcome::NotFound,
                }),
            ),
        ),
        (
            "response: a core failure",
            Envelope::new(
                (16u8..32).collect(),
                Payload::Response(Response {
                    request,
                    result: Outcome::Failure(Failure {
                        reason: Reason::Unsolved,
                        detail: None,
                    }),
                }),
            ),
        ),
        (
            "response: an extension failure reason, with detail",
            Envelope::new(
                (16u8..32).collect(),
                Payload::Response(Response {
                    request,
                    result: Outcome::Failure(Failure {
                        reason: Reason::Extension("deadline/v1:expired".into()),
                        detail: Some(b"after 60000 ms".to_vec()),
                    }),
                }),
            ),
        ),
        ("extensions, two of them critical", with_ext),
        (
            "unsolicited object",
            Envelope::new(
                nonce(),
                Payload::Object(Object::Definition(Definition {
                    spec_lang: "effect-sig@1".into(),
                    body: b"sendEmail : Email -> Unit".to_vec(),
                    context: BTreeSet::new(),
                })),
            ),
        ),
    ]
}

fn envelope_fields(payload: Value) -> Vec<(&'static str, Value)> {
    vec![
        ("type", t("envelope")),
        ("version", u(1)),
        ("nonce", b(&nonce())),
        ("payload", payload),
        ("ext", m(vec![])),
        ("critical", arr(vec![])),
    ]
}

fn fetch() -> Value {
    m(vec![("type", t("fetch")), ("hash", mh(&named("x")))])
}

fn response(result: Value) -> Value {
    m(vec![
        ("type", t("response")),
        ("request", mh(&named("x"))),
        ("result", result),
    ])
}

fn invalid_envelopes() -> Vec<(&'static str, &'static str, Value)> {
    let ext = |entries: Vec<(&str, Value)>| m(entries);
    vec![
        (
            "version 2",
            "unsupported_version",
            m(with(envelope_fields(fetch()), "version", u(2))),
        ),
        (
            "version 0",
            "unsupported_version",
            m(with(envelope_fields(fetch()), "version", u(0))),
        ),
        (
            "version as text",
            "invalid",
            m(with(envelope_fields(fetch()), "version", t("1"))),
        ),
        (
            "nonce of 15 bytes",
            "invalid",
            m(with(envelope_fields(fetch()), "nonce", b(&[0; 15]))),
        ),
        (
            "nonce of 65 bytes",
            "invalid",
            m(with(envelope_fields(fetch()), "nonce", b(&[0; 65]))),
        ),
        (
            "without critical",
            "invalid",
            m(without(envelope_fields(fetch()), "critical")),
        ),
        (
            "without ext",
            "invalid",
            m(without(envelope_fields(fetch()), "ext")),
        ),
        (
            "envelope with an undefined key",
            "invalid",
            m(with(envelope_fields(fetch()), "sender", t("me"))),
        ),
        (
            "critical namespace absent from ext",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "critical",
                arr(vec![t("deadline/v1")]),
            )),
        ),
        (
            "critical out of order",
            "invalid",
            m(with(
                with(
                    envelope_fields(fetch()),
                    "ext",
                    ext(vec![("signed/v1", b(b"")), ("budget/v1", b(b""))]),
                ),
                "critical",
                arr(vec![t("signed/v1"), t("budget/v1")]),
            )),
        ),
        (
            "critical with a repeat",
            "invalid",
            m(with(
                with(
                    envelope_fields(fetch()),
                    "ext",
                    ext(vec![("budget/v1", b(b""))]),
                ),
                "critical",
                arr(vec![t("budget/v1"), t("budget/v1")]),
            )),
        ),
        (
            "ext namespace with capitals",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "ext",
                ext(vec![("Deadline/v1", b(b""))]),
            )),
        ),
        (
            "ext namespace without a version",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "ext",
                ext(vec![("deadline", b(b""))]),
            )),
        ),
        (
            "ext namespace with version 0",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "ext",
                ext(vec![("deadline/v0", b(b""))]),
            )),
        ),
        (
            "extension data that is not a byte string",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "ext",
                ext(vec![("deadline/v1", u(5))]),
            )),
        ),
        (
            "payload of an unknown type",
            "invalid",
            m(envelope_fields(m(vec![("type", t("ping"))]))),
        ),
        (
            "payload: an envelope",
            "invalid",
            m(envelope_fields(m(envelope_fields(fetch())))),
        ),
        (
            "fetch with an undefined key",
            "invalid",
            m(envelope_fields(m(vec![
                ("type", t("fetch")),
                ("hash", mh(&named("x"))),
                ("goal", u(0)),
            ]))),
        ),
        (
            "failure with an unknown reason",
            "invalid",
            m(envelope_fields(response(m(vec![
                ("type", t("failure")),
                ("reason", t("nope")),
            ])))),
        ),
        (
            "failure with an empty detail",
            "invalid",
            m(envelope_fields(response(m(vec![
                ("type", t("failure")),
                ("reason", t("refused")),
                ("detail", b(b"")),
            ])))),
        ),
        (
            "result that is a call",
            "invalid",
            m(envelope_fields(response(fetch()))),
        ),
        (
            "not_found with an undefined key",
            "invalid",
            m(envelope_fields(response(m(vec![
                ("type", t("not_found")),
                ("hash", mh(&named("x"))),
            ])))),
        ),
    ]
}

fn message_vectors() -> Json {
    let mut out = Vec::new();
    for (name, envelope) in envelopes() {
        let bytes = envelope.encode();
        assert_eq!(Envelope::decode(&bytes).as_ref(), Ok(&envelope), "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        }));
    }
    for (name, error, value) in invalid_envelopes() {
        let bytes = cbor::encode(&value);
        let got = Envelope::decode(&bytes);
        assert!(got.is_err(), "invalid envelope accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": error }));
    }
    json!({
        "description": "Messages (spec/core.md, Sections 5 and 6). A valid vector decodes as an envelope and re-encodes to the same bytes, and `request_hash` is the SHA-256 digest of its bytes. An invalid vector is well-formed in the encoding profile but is not a valid envelope, and MUST be rejected; `error` is `unsupported_version` if the only defect is the protocol version, and `invalid` otherwise.",
        "vectors": out,
    })
}

// --- Extensions. Every vector is a valid envelope under the core.

/// A call carrying `data` under `namespace`.
fn carrying(namespace: &str, data: Vec<u8>) -> Envelope {
    let mut envelope = Envelope::new(nonce(), Payload::Call(Call::Solve(lean_goal())));
    envelope.ext.insert(namespace.to_string(), data);
    envelope
}

fn deadline_vectors() -> Json {
    let ms = |n: u64| Deadline::from_millis(n).unwrap();
    let valid = vec![
        ("a deadline of one minute", ms(60_000), false),
        ("a critical deadline", ms(60_000), true),
        ("1 ms, the shortest", ms(1), false),
        ("2^64 - 1 ms, the longest", ms(u64::MAX), false),
    ];
    let timeout = |n: u64| cbor::encode(&m(vec![("timeout_ms", u(n))]));
    let invalid: Vec<(&str, Vec<u8>)> = vec![
        ("zero", timeout(0)),
        ("a bare integer, not a map", cbor::encode(&u(60_000))),
        ("without timeout_ms", cbor::encode(&m(vec![]))),
        (
            "timeout_ms as text",
            cbor::encode(&m(vec![("timeout_ms", t("60000"))])),
        ),
        (
            "an undefined key",
            cbor::encode(&m(vec![("timeout_ms", u(60_000)), ("start", u(0))])),
        ),
        (
            "seconds, under another key",
            cbor::encode(&m(vec![("timeout_s", u(60))])),
        ),
        // `{"timeout_ms": 60000}`, with the integer in eight bytes rather than four.
        (
            "data not in the encoding profile",
            unhex("a16a74696d656f75745f6d731b000000000000ea60"),
        ),
        (
            "data followed by another byte",
            [timeout(60_000), vec![0x00]].concat(),
        ),
        ("empty data", vec![]),
    ];
    let mut out = Vec::new();
    for (name, deadline, critical) in valid {
        let mut envelope = Envelope::new(nonce(), Payload::Call(Call::Solve(lean_goal())));
        deadline.attach(&mut envelope, critical);
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(Deadline::of(&decoded), Ok(Some(deadline)), "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "timeout_ms": deadline.timeout_ms.get(),
        }));
    }
    for (name, data) in invalid {
        let bytes = carrying(deadline::NAMESPACE, data).encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(Deadline::of(&decoded).is_err(), "accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": "invalid" }));
    }
    json!({
        "description": "The deadline/v1 extension (spec/deadline-v1.md, Section 2). Every vector is a valid envelope under the core. For a valid vector, the data under `deadline/v1` in `ext` decodes, re-encodes to the same bytes, and states the timeout `timeout_ms`. For an invalid vector, the data is not valid deadline/v1 data, and a receiver that implements the extension MUST discard the message; `error` is `invalid`.",
        "vectors": out,
    })
}

/// The private keys of RFC 8032, Section 7.1, tests 1 and 2.
const SECRET_1: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const SECRET_2: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";

fn secret(hex: &str) -> [u8; 32] {
    unhex(hex).try_into().unwrap()
}

/// `envelope` with `signed/v1` data of `key` and `signature`.
fn with_signature(mut envelope: Envelope, key: [u8; 32], signature: [u8; 64]) -> Envelope {
    let data = Signed {
        key: PublicKey(key),
        signature,
    }
    .encode();
    envelope.ext.insert(signed::NAMESPACE.to_string(), data);
    envelope
}

/// Signs `envelope` with key `[a]B + a_torsion` and R = `[r]B + r_torsion`.
fn sign_by_hand(
    envelope: Envelope,
    a: Scalar,
    a_torsion: EdwardsPoint,
    r: Scalar,
    r_torsion: EdwardsPoint,
) -> Envelope {
    let key = (a * ED25519_BASEPOINT_POINT + a_torsion)
        .compress()
        .to_bytes();
    let big_r = (r * ED25519_BASEPOINT_POINT + r_torsion)
        .compress()
        .to_bytes();
    let digest: [u8; 64] = Sha512::new()
        .chain_update(big_r)
        .chain_update(key)
        .chain_update(signed::signed_bytes(&envelope))
        .finalize()
        .into();
    let k = Scalar::from_bytes_mod_order_wide(&digest);
    let s = r + k * a;
    let mut signature = [0u8; 64];
    signature[..32].copy_from_slice(&big_r);
    signature[32..].copy_from_slice(s.as_bytes());
    with_signature(envelope, key, signature)
}

/// `n + L` as 32 little-endian bytes, for `n` < L.
fn plus_order(n: &[u8]) -> [u8; 32] {
    const L: [u8; 32] = [
        0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde,
        0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
    ];
    let mut out = [0u8; 32];
    let mut carry = 0u16;
    for i in 0..32 {
        let sum = u16::from(n[i]) + u16::from(L[i]) + carry;
        out[i] = sum as u8;
        carry = sum >> 8;
    }
    assert_eq!(carry, 0);
    out
}

fn signed_vectors() -> Json {
    let goal = lean_goal();
    let call = || Envelope::new(nonce(), Payload::Call(Call::Solve(goal.clone())));

    let mut plain = call();
    signed::sign(&mut plain, &secret(SECRET_1));

    let mut critical = call();
    Deadline::from_millis(60_000)
        .unwrap()
        .attach(&mut critical, true);
    critical.critical.insert(signed::NAMESPACE.to_string());
    signed::sign(&mut critical, &secret(SECRET_1));

    let mut response = Envelope::new(
        (16u8..32).collect(),
        Payload::Response(Response {
            request: critical.request_hash(),
            result: Outcome::Object(Object::Construction(Construction {
                goal: goal.content_hash(),
                term: b"Nat.add_comm".to_vec(),
                holes: Holes::new(),
                deps: BTreeSet::new(),
            })),
        }),
    );
    signed::sign(&mut response, &secret(SECRET_2));

    let valid = vec![
        ("a signed call", SECRET_1, plain.clone()),
        (
            "a signed call, critical, with a critical deadline",
            SECRET_1,
            critical,
        ),
        (
            "a signed response to the critical signed call",
            SECRET_2,
            response,
        ),
    ];

    let data = Signed::of(&plain).unwrap().unwrap();
    let key = data.key.0;
    let signature = data.signature;
    let malformed: Vec<(&str, Value)> = vec![
        ("data that is not a map", b(&key)),
        ("without signature", m(vec![("key", b(&key))])),
        ("without key", m(vec![("signature", b(&signature))])),
        (
            "a key of 31 bytes",
            m(vec![("key", b(&key[..31])), ("signature", b(&signature))]),
        ),
        (
            "a signature of 63 bytes",
            m(vec![("key", b(&key)), ("signature", b(&signature[..63]))]),
        ),
        (
            "the key as text",
            m(vec![
                ("key", t(&PublicKey(key).to_string())),
                ("signature", b(&signature)),
            ]),
        ),
        (
            "an undefined key",
            m(vec![
                ("key", b(&key)),
                ("signature", b(&signature)),
                ("alg", t("ed25519")),
            ]),
        ),
    ];

    let mut tampered = plain.clone();
    tampered.nonce[0] ^= 1;
    let mut made_critical = plain.clone();
    made_critical.critical.insert(signed::NAMESPACE.to_string());
    let mut high_s = signature;
    high_s[32..].copy_from_slice(&plus_order(&signature[32..]));
    let neutral = {
        let mut point = [0u8; 32];
        point[0] = 1;
        point
    };
    let a = Scalar::from_bytes_mod_order(secret(SECRET_1));
    let r = Scalar::from_bytes_mod_order(secret(SECRET_2));
    let zero = EdwardsPoint::default();
    let torsion = EIGHT_TORSION[1];
    // The cofactorless equation holds here only if 8 divides k.
    let mixed_key = (0u8..)
        .map(|i| {
            let mut envelope = call();
            envelope.nonce[15] = i;
            sign_by_hand(envelope, a, torsion, r, zero)
        })
        .find(|e| signed::verify(e).is_err())
        .unwrap();
    let bad_signatures = vec![
        ("the envelope changed after signing", tampered),
        ("signed/v1 made critical after signing", made_critical),
        (
            "the signature of another key",
            with_signature(
                plain.clone(),
                signed::public_key(&secret(SECRET_2)).0,
                signature,
            ),
        ),
        (
            "S not less than L",
            with_signature(plain.clone(), key, high_s),
        ),
        (
            "the neutral element as key and R, with S = 0",
            with_signature(
                plain.clone(),
                neutral,
                [neutral, [0; 32]].concat().try_into().unwrap(),
            ),
        ),
        ("a key with a small-order component", mixed_key),
        (
            "R with a small-order component",
            sign_by_hand(call(), a, zero, r, torsion),
        ),
    ];

    let mut out = Vec::new();
    for (name, secret_hex, envelope) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        let key = signed::public_key(&secret(secret_hex));
        assert_eq!(signed::verify(&decoded), Ok(Some(key)), "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "secret_key": secret_hex,
            "key": key.to_string(),
            "signed_bytes": hex(&signed::signed_bytes(&decoded)),
            "request_hash": decoded.request_hash().to_string(),
        }));
    }
    let malformed = malformed.into_iter().map(|(name, data)| {
        let envelope = carrying(signed::NAMESPACE, cbor::encode(&data));
        (name, "invalid", envelope)
    });
    let bad = bad_signatures
        .into_iter()
        .map(|(name, envelope)| (name, "signature", envelope));
    for (name, error, envelope) in malformed.chain(bad) {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        let got = signed::verify(&decoded);
        let kind = match got {
            Err(Error::BadSignature) => "signature",
            Err(_) => "invalid",
            Ok(_) => panic!("accepted: {name}"),
        };
        assert_eq!(kind, error, "{name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": error }));
    }
    json!({
        "description": "The signed/v1 extension (spec/signed-v1.md). Every vector is a valid envelope under the core. For a valid vector, the data under `signed/v1` in `ext` decodes and re-encodes to the same bytes; `signed_bytes` are the bytes signed (Section 3); the signature verifies under `key` (Section 5); signing `signed_bytes` with `secret_key` as RFC 8032, Section 5.1.6 specifies gives the same signature; and `request_hash` is the SHA-256 digest of the envelope's bytes. For an invalid vector, a receiver that implements the extension MUST discard the message; `error` is `invalid` if the data violates the encoding profile or does not match spec/signed-v1.cddl, and `signature` if the signature does not verify.",
        "vectors": out,
    })
}

fn write(dir: &Path, name: &str, value: Json) {
    let text = serde_json::to_string_pretty(&value).unwrap() + "\n";
    std::fs::write(dir.join(name), text).unwrap();
}

// --- inclusion/v1

/// `root` depends on `partial`, which has the hole `hole`, whose context has `definition`.
struct Tree {
    definition: Object,
    hole: Object,
    partial: Object,
    partial_goal: Object,
    root: Object,
}

fn tree() -> Tree {
    let definition = Definition {
        spec_lang: "lean4@4.35.0".into(),
        body: b"def Sorted : List Nat -> Prop".to_vec(),
        context: BTreeSet::new(),
    };
    let hole_goal = Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: b"Sorted (merge l r)".to_vec(),
        context: [definition.content_hash()].into_iter().collect(),
    };
    let partial_goal = hole("\u{2200} l, Sorted (mergeSort l)");
    let partial = Construction {
        goal: partial_goal.content_hash(),
        term: b"mergeSort.induct ?merge".to_vec(),
        holes: [hole_goal.clone(), hole("mergeSort l ~ l")]
            .into_iter()
            .collect(),
        deps: BTreeSet::new(),
    };
    let root = Construction {
        goal: hole("Sorted (mergeSort [3, 1, 2])").content_hash(),
        term: b"sorted_mergeSort [3, 1, 2]".to_vec(),
        holes: Holes::new(),
        deps: [partial.content_hash()].into_iter().collect(),
    };
    Tree {
        definition: Object::Definition(definition),
        hole: Object::Goal(hole_goal),
        partial: Object::Construction(partial),
        partial_goal: Object::Goal(partial_goal),
        root: Object::Construction(root),
    }
}

fn header_value(object: &Object) -> Value {
    cbor::decode(&object.header()).unwrap()
}

fn link_value(header: Value, field: &str) -> Value {
    m(vec![("header", header), ("field", t(field))])
}

fn proof_value(links: Vec<Value>) -> Value {
    m(vec![("type", t("inclusion_proof")), ("path", arr(links))])
}

fn proof(chain: &[&Object]) -> Proof {
    Proof::from_chain(chain).unwrap()
}

fn proof_vector(name: &str, data: &[u8], subject: &Object, root: &Hash) -> Json {
    let outcome = Proof::decode(data).map_err(|_| "invalid").and_then(|p| {
        p.verify_root(&Header::from(subject), root)
            .map_err(|_| "unproven")
    });
    let mut v = json!({
        "name": name,
        "kind": "proof",
        "hex": hex(data),
        "subject": hex(&subject.encode()),
        "root": root.to_string(),
        "valid": outcome.is_ok(),
    });
    if let Err(error) = outcome {
        v["error"] = json!(error);
    }
    v
}

fn construction_header(holes: Vec<Value>, deps: Vec<Value>) -> Value {
    m(vec![
        ("type", t("construction")),
        ("goal", mh(&named("goal"))),
        ("term", mh(&named("term"))),
        ("holes", arr(holes)),
        ("deps", arr(deps)),
    ])
}

fn inclusion_proof_vectors(tree: &Tree) -> Vec<Json> {
    let Tree {
        definition,
        hole,
        partial,
        partial_goal,
        root,
    } = tree;
    let mut out = Vec::new();
    let valid: Vec<(&str, Vec<&Object>)> = vec![
        ("a hole of a construction", vec![partial, hole]),
        ("the goal of a construction", vec![partial, partial_goal]),
        ("a definition in a goal's context", vec![hole, definition]),
        ("a construction among the dependencies", vec![root, partial]),
        (
            "three links: a dependency, a hole, a definition in its context",
            vec![root, partial, hole, definition],
        ),
        ("an empty path: the subject is the root", vec![partial]),
    ];
    for (name, chain) in valid {
        let (subject, first) = (chain[chain.len() - 1], chain[0]);
        let v = proof_vector(
            name,
            &proof(&chain).encode(),
            subject,
            &first.content_hash(),
        );
        assert_eq!(v["valid"], json!(true), "{name}");
        out.push(v);
    }
    let h = header_value;
    let altered = {
        let Object::Construction(mut c) = partial.clone() else {
            unreachable!()
        };
        c.holes = [
            self::hole("mergeSort l ~ l"),
            self::hole("Sorted (merge r l)"),
        ]
        .into_iter()
        .collect();
        Object::Construction(c)
    };
    let impossible = construction_header(vec![mh(&partial.content_hash())], vec![]);
    let impossible_root = Hash::of(&cbor::encode(&impossible));
    let mut spec_in_full = h(hole);
    if let Value::Map(entries) = &mut spec_in_full {
        for (k, v) in entries.iter_mut() {
            if k == b"spec" {
                *v = b(b"Sorted (merge l r)");
            }
        }
    }
    let (lo, hi) = {
        let mut pair = [named("a"), named("b")];
        pair.sort();
        (pair[0], pair[1])
    };
    let mut wrong_code = partial.content_hash().to_multihash();
    wrong_code[0] = 0x13;
    let invalid: Vec<(&str, Value, &Object, Hash, &str)> = vec![
        (
            "wrong root: a valid proof of inclusion in another object",
            proof_value(vec![link_value(h(partial), "holes")]),
            hole,
            root.content_hash(),
            "unproven",
        ),
        (
            "wrong hash: the header lists another hole",
            proof_value(vec![link_value(h(&altered), "holes")]),
            hole,
            altered.content_hash(),
            "unproven",
        ),
        (
            "wrong position: a hole stated as a dependency",
            proof_value(vec![link_value(h(partial), "deps")]),
            hole,
            partial.content_hash(),
            "unproven",
        ),
        (
            "wrong position: a hole stated as the goal",
            proof_value(vec![link_value(h(partial), "goal")]),
            hole,
            partial.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: the first link missing",
            proof_value(vec![
                link_value(h(partial), "holes"),
                link_value(h(hole), "context"),
            ]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: a middle link missing",
            proof_value(vec![
                link_value(h(root), "deps"),
                link_value(h(hole), "context"),
            ]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: the last link missing",
            proof_value(vec![
                link_value(h(root), "deps"),
                link_value(h(partial), "holes"),
            ]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "wrong kind: a construction among a header's holes",
            proof_value(vec![link_value(impossible, "holes")]),
            partial,
            impossible_root,
            "unproven",
        ),
        (
            "a link whose header is an object, not a header",
            proof_value(vec![link_value(spec_in_full, "context")]),
            definition,
            hole.content_hash(),
            "invalid",
        ),
        (
            "a field that the header's kind lacks: holes of a goal",
            proof_value(vec![link_value(h(hole), "holes")]),
            definition,
            hole.content_hash(),
            "invalid",
        ),
        (
            "a field that is not a reference field: term",
            proof_value(vec![link_value(h(partial), "term")]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a header with holes out of order",
            proof_value(vec![link_value(
                construction_header(vec![mh(&hi), mh(&lo)], vec![]),
                "holes",
            )]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a header hash with an unregistered algorithm code",
            proof_value(vec![link_value(
                construction_header(vec![], vec![b(&wrong_code)]),
                "deps",
            )]),
            partial,
            root.content_hash(),
            "invalid",
        ),
        (
            "a link without its field",
            proof_value(vec![m(vec![("header", h(partial))])]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a link with an undefined key",
            proof_value(vec![m(vec![
                ("header", h(partial)),
                ("field", t("holes")),
                ("index", u(0)),
            ])]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a proof with an undefined key",
            m(vec![
                ("type", t("inclusion_proof")),
                ("path", arr(vec![link_value(h(partial), "holes")])),
                ("root", mh(&partial.content_hash())),
            ]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a request where a proof is required",
            m(vec![
                ("type", t("inclusion_request")),
                ("root", mh(&partial.content_hash())),
            ]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
    ];
    for (name, value, subject, root, error) in invalid {
        let v = proof_vector(name, &cbor::encode(&value), subject, &root);
        assert_eq!(v["error"], json!(error), "{name}");
        out.push(v);
    }
    let data = cbor::encode(&proof_value(vec![link_value(
        construction_header(vec![mh(&partial.content_hash())], vec![]),
        "holes",
    )]));
    assert_eq!(
        Proof::decode(&data).unwrap().verify(&Header::from(partial)),
        Err(Rejection::WrongKind(0))
    );
    out
}

fn inclusion_request_vectors(tree: &Tree) -> Vec<Json> {
    let root = tree.root.content_hash();
    let request = Request { root };
    assert_eq!(Request::decode(&request.encode()), Ok(request));
    let mut out = vec![json!({
        "name": "request",
        "kind": "request",
        "hex": hex(&request.encode()),
        "root": root.to_string(),
        "valid": true,
    })];
    let fields = || vec![("type", t("inclusion_request")), ("root", mh(&root))];
    let invalid = [
        ("request without its root", m(without(fields(), "root"))),
        (
            "request with an undefined key",
            m(with(fields(), "path", arr(vec![]))),
        ),
        (
            "request whose root is text",
            m(with(fields(), "root", t(&root.to_string()))),
        ),
        (
            "request whose root is a byte short",
            m(with(fields(), "root", b(&root.to_multihash()[..33]))),
        ),
        (
            "proof where a request is required",
            proof_value(vec![link_value(header_value(&tree.partial), "holes")]),
        ),
    ];
    for (name, value) in invalid {
        let data = cbor::encode(&value);
        assert!(Request::decode(&data).is_err(), "{name}");
        out.push(json!({
            "name": name,
            "kind": "request",
            "hex": hex(&data),
            "valid": false,
            "error": "invalid",
        }));
    }
    out
}

fn inclusion_message_vectors(tree: &Tree) -> Vec<Json> {
    let Tree {
        definition,
        hole,
        partial,
        root,
        ..
    } = tree;
    let Object::Goal(hole_goal) = hole.clone() else {
        unreachable!()
    };
    let fetch = Request {
        root: root.content_hash(),
    }
    .fetch(nonce(), hole.content_hash());
    let respond = |result: Outcome, data: Vec<u8>| {
        let mut e = Envelope::new(
            (16u8..32).collect(),
            Payload::Response(Response {
                request: fetch.request_hash(),
                result,
            }),
        );
        e.ext.insert(NAMESPACE.into(), data);
        e
    };
    let carrying = |payload: Payload, data: Vec<u8>| {
        let mut e = Envelope::new(nonce(), payload);
        e.ext.insert(NAMESPACE.into(), data);
        e
    };
    let request = Request {
        root: root.content_hash(),
    }
    .encode();
    let to_hole = proof(&[root, partial, hole]).encode();
    let answer = respond(Outcome::Object(hole.clone()), to_hole.clone());
    assert_eq!(inclusion::included(&fetch, &answer), Ok(true));
    let messages: Vec<(&str, Envelope, Option<&Object>, Option<&str>)> = vec![
        (
            "fetch carrying a critical request",
            fetch.clone(),
            None,
            None,
        ),
        ("response carrying a proof", answer, Some(root), None),
        (
            "solve carrying a proof that its goal is a hole",
            carrying(
                Payload::Call(Call::Solve(hole_goal.clone())),
                proof(&[partial, hole]).encode(),
            ),
            Some(partial),
            None,
        ),
        (
            "unsolicited object carrying a proof",
            carrying(
                Payload::Object(definition.clone()),
                proof(&[hole, definition]).encode(),
            ),
            Some(hole),
            None,
        ),
        (
            "fetch carrying a proof",
            carrying(
                Payload::Call(Call::Fetch(hole.content_hash())),
                proof(&[partial, hole]).encode(),
            ),
            None,
            Some("invalid"),
        ),
        (
            "solve carrying a request",
            carrying(Payload::Call(Call::Solve(hole_goal)), request),
            None,
            Some("invalid"),
        ),
        (
            "not_found carrying a proof",
            respond(Outcome::NotFound, proof(&[partial, hole]).encode()),
            None,
            Some("invalid"),
        ),
        (
            "extension data outside the encoding profile",
            carrying(
                Payload::Call(Call::Fetch(hole.content_hash())),
                vec![0x18, 0x17],
            ),
            None,
            Some("invalid"),
        ),
        (
            "response carrying a proof for another subject",
            respond(Outcome::Object(partial.clone()), to_hole),
            None,
            Some("unproven"),
        ),
        (
            "response carrying a proof of inclusion in another root",
            respond(
                Outcome::Object(hole.clone()),
                proof(&[partial, hole]).encode(),
            ),
            Some(root),
            Some("unproven"),
        ),
    ];
    let mut out = Vec::new();
    for (name, envelope, expected, error) in messages {
        let bytes = envelope.encode();
        assert_eq!(Envelope::decode(&bytes).as_ref(), Ok(&envelope), "{name}");
        let got = match inclusion::check(&envelope) {
            Err(Discard::Invalid(_)) => Some("invalid"),
            Err(Discard::Unproven(_)) => Some("unproven"),
            Err(Discard::Mismatch(_)) => unreachable!(),
            Ok(Carried::Proof(_, r)) if expected.is_some_and(|e| e.content_hash() != r) => {
                Some("unproven")
            }
            Ok(_) => None,
        };
        assert_eq!(got, error, "{name}");
        let mut v = json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": error.is_none(),
            "request_hash": envelope.request_hash().to_string(),
        });
        if let Some(root) = expected {
            v["root"] = json!(root.content_hash().to_string());
        }
        if let Some(error) = error {
            v["error"] = json!(error);
        }
        out.push(v);
    }
    out
}

fn inclusion_vectors() -> Json {
    let tree = tree();
    let mut out = inclusion_proof_vectors(&tree);
    out.extend(inclusion_request_vectors(&tree));
    out.extend(inclusion_message_vectors(&tree));
    json!({
        "description": "The inclusion/v1 extension (spec/inclusion-v1.md). A `proof` vector is extension data, with the encoding of its `subject` and an expected `root`: a valid vector decodes as an inclusion-proof, re-encodes to the same bytes, and is valid for the subject with that root. A `request` vector is extension data: a valid vector decodes as an inclusion-request naming `root`, and re-encodes to the same bytes. A `message` vector is an envelope that conforms to spec/core.md, with its `request_hash`: a valid vector carries the inclusion/v1 data that Section 6 permits on it, and any proof is valid for its subject, with `root`, if given, as the expected root. An invalid vector MUST be rejected; `error` is `unproven` if the data is a well-formed proof that is invalid (Section 3.3), and `invalid` otherwise.",
        "vectors": out,
    })
}

fn main() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors");
    std::fs::create_dir_all(&dir).unwrap();
    write(&dir, "cbor.json", cbor_vectors());
    write(&dir, "objects.json", object_vectors());
    write(&dir, "messages.json", message_vectors());
    write(&dir, "deadline-v1.json", deadline_vectors());
    write(&dir, "signed-v1.json", signed_vectors());
    write(&dir, "inclusion-v1.json", inclusion_vectors());
}
