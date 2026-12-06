//! Writes the conformance vectors in `vectors/` (run from `rust/`:
//! `cargo run --example gen_vectors --all-features`). The files are the source of truth: `tests/vectors.rs`
//! checks this crate against them, and they're meant for checking any other implementation.
//! Regenerate them only when the spec changes, and review the diff.

mod budget_v1;
mod dafny;
mod deadline_v1;
mod exchange_v1;
mod execution_v1;
mod forms;
mod http;
mod inclusion_v1;
mod jobs_v1;
mod lean4;
mod lean4_identity;
mod reuse_v1;
mod rocq;
mod signatures;
mod signed_v1;
mod verus;

use cronch_protocol::cbor::{self, Value};
use cronch_protocol::hash::MULTIHASH_LEN;
use cronch_protocol::{Call, Construction, Definition, Envelope, Extension, Failure, Goal, Hash};
use cronch_protocol::{Holes, Object, Outcome, Payload, Reason, Response};
use serde_json::{json, Value as Json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// The private keys of `ed25519` and `ml_dsa_65`, each a 32-byte seed in hex.
fn secret_key(ed25519: Option<&str>, ml_dsa_65: Option<&str>) -> cronch_protocol::SecretKey {
    let seed = |h: &str| -> [u8; 32] { unhex(h).try_into().unwrap() };
    cronch_protocol::SecretKey::new(ed25519.map(seed), ml_dsa_65.map(seed)).unwrap()
}

/// A secret key as the vectors write it: each seed in hex, under its algorithm's name.
fn secret_json(secret: &cronch_protocol::SecretKey) -> Json {
    let mut out = serde_json::Map::new();
    if let Some(s) = secret.ed25519() {
        out.insert("Ed25519".into(), json!(hex(s)));
    }
    if let Some(s) = secret.ml_dsa_65() {
        out.insert("ML-DSA-65".into(), json!(hex(s)));
    }
    Json::Object(out)
}

/// A value's data item, for building maps by hand.
fn item(encoding: &[u8]) -> Value {
    cbor::decode(encoding).unwrap()
}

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

fn respond(request: Hash, result: Outcome) -> Envelope {
    Envelope::new(
        (16u8..32).collect(),
        Payload::Response(Response { request, result }),
    )
}

/// Stand-in hashes, for references to objects the vectors do not include.
fn named(name: &str) -> Hash {
    Hash::of(name.as_bytes())
}

/// Two stand-in hashes, the lesser first.
fn ordered_pair() -> (Hash, Hash) {
    let mut pair = [named("a"), named("b")];
    pair.sort();
    (pair[0], pair[1])
}

/// The multihash of `hash` with an unassigned function code.
fn wrong_code(hash: &Hash) -> [u8; MULTIHASH_LEN] {
    let mut multihash = hash.to_multihash();
    multihash[0] = 0x13;
    multihash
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

const LEAN: &str = "lean4@4.35.0";
const EFFECT_SIG: &str = "effect-sig@1";
const ADD_COMM: &str = "Nat.add_comm";

fn lean_goal() -> Goal {
    hole("\u{2200} (a b : Nat), a + b = b + a")
}

fn hole(spec: &str) -> Goal {
    Goal {
        spec_lang: LEAN.into(),
        spec: spec.as_bytes().to_vec(),
        context: BTreeSet::new(),
    }
}

fn effect_signature() -> Definition {
    Definition {
        spec_lang: EFFECT_SIG.into(),
        body: b"sendEmail : Email -> Unit".to_vec(),
        context: BTreeSet::new(),
    }
}

/// A complete construction for `goal`, with no dependencies.
fn add_comm(goal: Hash) -> Construction {
    Construction {
        goal,
        term: ADD_COMM.as_bytes().to_vec(),
        holes: Holes::new(),
        deps: BTreeSet::new(),
    }
}

fn objects() -> Vec<(&'static str, Object)> {
    let goal = lean_goal();
    let with_context = Goal {
        spec_lang: LEAN.into(),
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
        deps: [named(ADD_COMM)].into_iter().collect(),
        ..add_comm(goal.content_hash())
    };
    let definition = Definition {
        spec_lang: EFFECT_SIG.into(),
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
        ("spec_lang", t(LEAN)),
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
    let (lo, hi) = ordered_pair();
    let wrong_code = wrong_code(&lo);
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
    let complete = add_comm(goal.content_hash());
    let mut with_ext = Envelope::new(nonce(), Payload::Call(Call::Solve(goal.clone())));
    // Namespaces `example-*` that no specification defines, so that their data is opaque to
    // every implementation.
    with_ext.ext = BTreeMap::from([
        ("example-a/v1".to_string(), vec![0xde, 0xad]),
        (
            "deadline/v1".to_string(),
            cbor::encode(&m(vec![("timeout_ms", u(60_000))])),
        ),
        ("example-b/v1".to_string(), vec![0x01]),
    ]);
    // Two required extensions, and a name that another namespace defines, in key order.
    for r in ["example-b/v1", "deadline/v1", "example-c/v1:part"] {
        with_ext.require(r);
    }
    // An extension call and result of a namespace that no specification defines, so that their
    // fields are opaque to every implementation.
    let example = |kind: &str, fields: Vec<(&str, Value)>| {
        Extension::new(
            kind,
            fields
                .into_iter()
                .map(|(k, v)| (k.to_string(), v))
                .collect(),
        )
        .unwrap()
    };
    let extension_call = Envelope::new(
        nonce(),
        Payload::Call(Call::Extension(example(
            "example-a/v1:look_up",
            vec![
                ("key", mh(&named("x"))),
                (
                    "options",
                    m(vec![("depth", u(2)), ("tags", arr(vec![t("a")]))]),
                ),
            ],
        ))),
    );
    let extension_request = extension_call.request_hash();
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
            respond(request, Outcome::Object(Object::Construction(complete))),
        ),
        ("response: not found", respond(request, Outcome::NotFound)),
        (
            "response: a core failure",
            respond(
                request,
                Outcome::Failure(Failure {
                    reason: Reason::Unsolved,
                    detail: None,
                }),
            ),
        ),
        (
            "response: an extension failure reason, with detail",
            respond(
                request,
                Outcome::Failure(Failure {
                    reason: Reason::Extension("deadline/v1:expired".into()),
                    detail: Some(b"after 60000 ms".to_vec()),
                }),
            ),
        ),
        (
            "extensions, two of them required, and a required extension name",
            with_ext,
        ),
        (
            "response: unsupported, listing requirements not understood",
            respond(
                request,
                Outcome::Failure(Failure::unsupported(&["example-b/v1", "example-c/v1:part"])),
            ),
        ),
        (
            "response: unsupported, without a detail",
            respond(request, Outcome::Failure(Failure::unsupported(&[]))),
        ),
        (
            "response: unsupported, requirements out of order, to discard",
            unsupported_with(
                request,
                arr(vec![t("example-c/v1:part"), t("example-b/v1")]),
            ),
        ),
        (
            "response: unsupported, a requirement repeated, to discard",
            unsupported_with(request, arr(vec![t("example-b/v1"), t("example-b/v1")])),
        ),
        (
            "response: unsupported, an empty list, to discard",
            unsupported_with(request, arr(vec![])),
        ),
        (
            "response: unsupported, a detail that isn't a list, to discard",
            unsupported_with(request, t("example-b/v1")),
        ),
        (
            "response: unsupported, a detail that isn't a requirement, to discard",
            unsupported_with(request, arr(vec![t("example-b")])),
        ),
        ("an extension call", extension_call),
        (
            "an extension call with no fields",
            Envelope::new(
                nonce(),
                Payload::Call(Call::Extension(example("example-a/v1:ping", vec![]))),
            ),
        ),
        (
            "response: an extension result",
            respond(
                extension_request,
                Outcome::Extension(example(
                    "example-a/v1:found",
                    vec![("hashes", arr(vec![mh(&named("y"))]))],
                )),
            ),
        ),
        (
            "unsolicited object",
            Envelope::new(
                nonce(),
                Payload::Object(Object::Definition(effect_signature())),
            ),
        ),
    ]
}

/// An `unsupported` failure whose detail is `detail`, whether or not it is a valid one.
fn unsupported_with(request: Hash, detail: Value) -> Envelope {
    respond(
        request,
        Outcome::Failure(Failure {
            reason: Reason::Unsupported,
            detail: Some(cbor::encode(&detail)),
        }),
    )
}

fn envelope_fields(payload: Value) -> Vec<(&'static str, Value)> {
    vec![
        ("type", t("envelope")),
        ("version", u(1)),
        ("nonce", b(&nonce())),
        ("payload", payload),
        ("ext", m(vec![])),
        ("required", arr(vec![])),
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
            "without required",
            "invalid",
            m(without(envelope_fields(fetch()), "required")),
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
            "required namespace not in ext",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                arr(vec![t("budget/v1")]),
            )),
        ),
        (
            "required namespaces out of order",
            "invalid",
            m(with(
                with(
                    envelope_fields(fetch()),
                    "ext",
                    ext(vec![("budget/v1", b(b"")), ("deadline/v1", b(b""))]),
                ),
                "required",
                arr(vec![t("deadline/v1"), t("budget/v1")]),
            )),
        ),
        (
            "required names in bytewise but not key order",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                arr(vec![t("ab/v1:long_name"), t("b/v1:x")]),
            )),
        ),
        (
            "a requirement repeated",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                arr(vec![t("budget/v1:calls"), t("budget/v1:calls")]),
            )),
        ),
        (
            "required as a map of extension data",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                ext(vec![("budget/v1", b(b""))]),
            )),
        ),
        (
            "requirement with capitals",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                arr(vec![t("budget/v1:Calls")]),
            )),
        ),
        (
            "requirement that is neither a namespace nor an extension name",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                arr(vec![t("budget")]),
            )),
        ),
        (
            "requirement that is not text",
            "invalid",
            m(with(
                envelope_fields(fetch()),
                "required",
                arr(vec![b(b"budget/v1")]),
            )),
        ),
        (
            "with critical, the former map of required extensions",
            "invalid",
            m(with(envelope_fields(fetch()), "critical", ext(vec![]))),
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
            "extension call whose type has no name",
            "invalid",
            m(envelope_fields(m(vec![("type", t("example-a/v1:"))]))),
        ),
        (
            "extension call whose type has no version",
            "invalid",
            m(envelope_fields(m(vec![("type", t("example-a:ping"))]))),
        ),
        (
            "extension call whose type has a capital",
            "invalid",
            m(envelope_fields(m(vec![("type", t("example-a/v1:Ping"))]))),
        ),
        (
            "extension call whose type is a namespace",
            "invalid",
            m(envelope_fields(m(vec![("type", t("example-a/v1"))]))),
        ),
        (
            "extension result whose type has a hyphen in its name",
            "invalid",
            m(envelope_fields(response(m(vec![(
                "type",
                t("example-a/v1:not-found"),
            )])))),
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
        let mut vector = json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        });
        if let Payload::Response(Response {
            result: Outcome::Failure(f),
            ..
        }) = &envelope.payload
        {
            match f.not_understood() {
                Some(Ok(names)) => vector["not_understood"] = json!(names),
                Some(Err(_)) => vector["discard"] = json!(true),
                None => {}
            }
        }
        out.push(vector);
    }
    for (name, error, value) in invalid_envelopes() {
        let bytes = cbor::encode(&value);
        let got = Envelope::decode(&bytes);
        assert!(got.is_err(), "invalid envelope accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": error }));
    }
    json!({
        "description": "Messages (spec/core.md, Sections 5 and 6). A valid vector decodes as an envelope and re-encodes to the same bytes, and `request_hash` is the SHA-256 digest of its bytes. An invalid vector is well-formed in the encoding profile but is not a valid envelope, and MUST be rejected; `error` is `unsupported_version` if the only defect is the protocol version, and `invalid` otherwise. A valid response whose result is an `unsupported` failure gives in `not_understood` the requirements its detail lists (none if it has no detail), or has `discard` true if its detail does not conform to Section 5.3, so that a requester MUST discard it (Section 6.3).",
        "vectors": out,
    })
}

// --- Shared by the extensions. Every extension vector is a valid envelope under the core.

/// A call carrying `data` under `namespace`.
fn carrying(namespace: &str, data: Vec<u8>) -> Envelope {
    let mut envelope = Envelope::new(nonce(), Payload::Call(Call::Solve(lean_goal())));
    envelope.ext.insert(namespace.to_string(), data);
    envelope
}

fn write(dir: &Path, name: &str, value: Json) {
    let text = serde_json::to_string_pretty(&value).unwrap() + "\n";
    std::fs::write(dir.join(name), text).unwrap();
}

fn main() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors");
    std::fs::create_dir_all(&dir).unwrap();
    write(&dir, "cbor.json", cbor_vectors());
    write(&dir, "objects.json", object_vectors());
    write(&dir, "forms.json", forms::vectors());
    write(&dir, "messages.json", message_vectors());
    write(&dir, "budget-v1.json", budget_v1::vectors());
    write(&dir, "deadline-v1.json", deadline_v1::vectors());
    write(&dir, "exchange-v1.json", exchange_v1::vectors());
    write(&dir, "execution-v1.json", execution_v1::vectors());
    write(&dir, "signed-v1.json", signed_v1::vectors());
    write(&dir, "inclusion-v1.json", inclusion_v1::vectors());
    write(&dir, "jobs-v1.json", jobs_v1::vectors());
    write(&dir, "http.json", http::vectors());
    write(&dir, "lean4.json", lean4::vectors(&dir));
    write(&dir, "lean4-identity.json", lean4_identity::vectors(&dir));
    write(&dir, "reuse-v1.json", reuse_v1::vectors());
    write(&dir, "rocq.json", rocq::vectors());
    write(&dir, "verus.json", verus::vectors());
    write(&dir, "dafny.json", dafny::vectors());
    write(&dir, "signatures.json", signatures::vectors());
}
