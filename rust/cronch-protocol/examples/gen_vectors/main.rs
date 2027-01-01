//! Writes the conformance vectors in `vectors/` (run from `rust/`:
//! `cargo run --example gen_vectors --all-features`). The files are the source of truth: `tests/vectors.rs`
//! checks this crate against them, and they're meant for checking any other implementation.
//! Regenerate them only when the spec changes, and review the diff.

mod bend2;
mod budget_v1;
mod dafny;
mod deadline_v1;
mod effects_v1;
mod exchange_log;
mod exchange_v1;
mod execution_v1;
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
use cronch_protocol::language;
use cronch_protocol::{
    Call, Construction, Definition, Envelope, Extension, Failure, Goal, Hash, Solve,
};
use cronch_protocol::{
    CheckReceipt, CheckResult, Language, LanguageFamily, Object, Outcome, Payload, Reason, Response,
};
use serde_json::{json, Value as Json};
use std::collections::BTreeMap;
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

thread_local! {
    /// The goals that a text cites by name, so that a source form's links say `["goal", g]` for
    /// them.
    static CITED: std::cell::RefCell<std::collections::BTreeSet<Hash>> = Default::default();
}

/// The name by which a text cites `goal`.
fn cite(goal: &Hash) -> String {
    CITED.with(|c| c.borrow_mut().insert(*goal));
    goal.to_string()
}

fn is_cited(h: &Hash) -> bool {
    CITED.with(|c| c.borrow().contains(h))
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
        Payload::Response(Response::new(request, result)),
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
        (
            "link: tag 42, the identity prefix, CIDv1, dag-cbor and a SHA2-256 multihash",
            "d82a58250001711220ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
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
        ("tag 42 around a text string", "d82a6161"),
        (
            "tag 42 around a multihash, without the CID prefix",
            "d82a58221220ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            "tag 42 without the identity multibase prefix",
            "d82a582401711220ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            "tag 42 with the raw codec, not dag-cbor",
            "d82a58250001551220ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            "tag 42 with a SHA2-512 multihash code",
            "d82a58250001711320ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            "tag 42 a byte short",
            "d82a58240001711220ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f200",
        ),
        (
            "tag 43 around a link's bytes",
            "d82b58250001711220ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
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

// --- Core objects: a language L, a definition D, a goal G whose spec links to D, a goal H, and
// constructions for G, one of them partial with H as its hole.

/// The forms of the family that only the vectors use.
const EXAMPLE_FORMS: &str = "form = { type: tstr, * tstr => any }\n";

/// The family that only the vectors use.
pub fn example_family() -> LanguageFamily {
    language::family("example", EXAMPLE_FORMS)
}

/// The one language of the example family: its prelude is empty.
pub fn example_language() -> Language {
    language::language(&example_family(), language::form("example/prelude", vec![]))
}

/// The one language of `effects`.
pub fn effects_language() -> Language {
    language::effects_language()
}

fn example() -> Hash {
    example_language().content_hash()
}

/// A form of the example language: a map whose `type` is `example/<name>`.
fn form(name: &str, mut entries: Vec<(&str, Value)>) -> Value {
    let ty = format!("example/{name}");
    entries.push(("type", t(&ty)));
    m(entries)
}

/// A goal stated in the example language, as text.
pub fn stated(text: &str) -> Goal {
    Goal {
        language: example(),
        spec: form("text", vec![("text", t(text))]),
    }
}

/// A partial construction: its term links to one goal, its hole.
pub fn partial() -> Construction {
    Construction {
        term: form(
            "expr",
            vec![
                ("text", t("Nat.rec ?0 add_succ")),
                (
                    "refs",
                    arr(vec![stated("forall b, 0 + b = b + 0")
                        .content_hash()
                        .to_link()]),
                ),
            ],
        ),
    }
}

/// The goal of most vectors.
pub fn example_goal() -> Goal {
    stated("forall a b, a + b = b + a")
}

/// A complete construction, with no links.
pub fn complete() -> Construction {
    Construction {
        term: form("text", vec![("text", t("add_comm"))]),
    }
}

/// A construction that is a checker's program.
pub fn checker() -> Construction {
    Construction {
        term: form("text", vec![("text", t("accept t for g when t proves g"))]),
    }
}

/// The check receipt that says the checker returned `result` on `construction` against `goal`,
/// signed with the first Ed25519 key of the `signed/v1` vectors.
fn check_receipt(construction: &Construction, goal: &Goal, result: CheckResult) -> CheckReceipt {
    cronch_protocol::signed::sign_check_receipt(
        construction.content_hash(),
        goal.content_hash(),
        checker().content_hash(),
        result,
        &signed_v1::ed25519_1(),
    )
    .unwrap()
}

/// The check receipt of most vectors: the checker passed the complete construction against the
/// goal.
pub fn example_check_receipt() -> CheckReceipt {
    check_receipt(&complete(), &example_goal(), CheckResult::Passed)
}

fn pure_program_goal() -> Goal {
    program_goal(&[], "every run is a prefix of [halted (2 * n)]")
}

fn effectful_program_goal() -> Goal {
    program_goal(
        &[(signatures::signature("http").content_hash(), &["get"])],
        "every run is a prefix of [requested http get url, answered r, halted r]",
    )
}

fn program(text: &str) -> Construction {
    Construction {
        term: form("text", vec![("text", t(text))]),
    }
}

fn effect_signature() -> Definition {
    Definition {
        language: example(),
        body: form("text", vec![("text", t("sendEmail : Email -> Unit"))]),
    }
}

/// The objects of the figure in spec/core.md.
fn figure() -> (Definition, Goal, Goal, Construction) {
    let d = Definition {
        language: example(),
        body: form("text", vec![("text", t("Sorted : List Nat -> Prop"))]),
    };
    let g = Goal {
        language: example(),
        spec: form(
            "expr",
            vec![
                ("text", t("forall l, Sorted (sort l)")),
                ("refs", arr(vec![d.content_hash().to_link()])),
            ],
        ),
    };
    let h = stated("forall a l, Sorted l -> Sorted (insert a l)");
    let c = Construction {
        term: form(
            "expr",
            vec![
                ("text", t("List.rec sorted_nil ?0")),
                (
                    "refs",
                    arr(vec![h.content_hash().to_link(), d.content_hash().to_link()]),
                ),
            ],
        ),
    };
    (d, g, h, c)
}

/// A program's goal, stated in the example language: the signatures and operations it may request,
/// each signature by its content hash, and a property of every run, as `lean4` states one
/// (spec/languages/lean4.md, Section 10.2).
pub fn program_goal(uses: &[(Hash, &[&str])], ensures: &str) -> Goal {
    let uses: Vec<String> = uses
        .iter()
        .map(|(signature, operations)| {
            let operations: Vec<String> = operations.iter().map(|o| format!("{o:?}")).collect();
            format!("(\"{signature}\", [{}])", operations.join(", "))
        })
        .collect();
    stated(&format!("Goal [{}] ({ensures})", uses.join(", ")))
}

fn objects() -> Vec<(&'static str, Object)> {
    let (d, g, h, c) = figure();
    vec![
        ("language family", Object::LanguageFamily(example_family())),
        ("language", Object::Language(example_language())),
        (
            "the effects family",
            Object::LanguageFamily(language::effects()),
        ),
        ("the effects language", Object::Language(effects_language())),
        (
            "the combinators family",
            Object::LanguageFamily(language::combinators()),
        ),
        (
            "the combinators language",
            Object::Language(language::combinators_language()),
        ),
        (
            "a tool: a checker for the example language, signed",
            Object::Tool(signed_v1::example_tool()),
        ),
        (
            "a tool whose role is defined later: a compiler",
            Object::Tool(signed_v1::example_tool_as("compiler")),
        ),
        (
            "not: the goal that goal H does not hold",
            Object::Goal(language::not(&h.content_hash())),
        ),
        (
            "all_of: the goal that one construction satisfies both G and H",
            Object::Goal(language::all_of(&[g.content_hash(), h.content_hash()]).unwrap()),
        ),
        (
            "any_of: the goal that a construction satisfies G or H",
            Object::Goal(language::any_of(&[g.content_hash(), h.content_hash()]).unwrap()),
        ),
        ("goal", Object::Goal(example_goal())),
        ("definition D", Object::Definition(d)),
        ("goal G, whose spec links to D", Object::Goal(g)),
        ("goal H", Object::Goal(h)),
        (
            "construction C, partial: its term links to H and D",
            Object::Construction(c),
        ),
        (
            "complete construction, no links",
            Object::Construction(complete()),
        ),
        ("definition", Object::Definition(effect_signature())),
        (
            "goal of a pure program: an effects goal with no uses",
            Object::Goal(pure_program_goal()),
        ),
        (
            "goal of an effectful program: an effects goal that uses http.get",
            Object::Goal(effectful_program_goal()),
        ),
        (
            "construction K, the program of a checker",
            Object::Construction(checker()),
        ),
        (
            "check receipt of a proof: K passed the complete construction against the goal",
            Object::CheckReceipt(example_check_receipt()),
        ),
        (
            "check receipt: K failed the complete construction against goal H",
            Object::CheckReceipt(check_receipt(&complete(), &figure().2, CheckResult::Failed)),
        ),
        (
            "check receipt of a partial construction: K passed C against G, relative to its hole H",
            Object::CheckReceipt(check_receipt(
                &figure().3,
                &figure().1,
                CheckResult::Passed,
            )),
        ),
        (
            "check receipt of a pure program: K passed it against its goal",
            Object::CheckReceipt(check_receipt(
                &program("fun n => halt (2 * n)"),
                &pure_program_goal(),
                CheckResult::Passed,
            )),
        ),
        (
            "check receipt of an effectful program: K passed it against its goal",
            Object::CheckReceipt(check_receipt(
                &program("fun url => get url >>= halt"),
                &effectful_program_goal(),
                CheckResult::Passed,
            )),
        ),
        (
            "check run, read as a check receipt: K passed the complete construction against the goal",
            Object::CheckRun(signed_v1::example_check_run()),
        ),
        (
            "goal whose spec holds every kind of item",
            Object::Goal(Goal {
                language: example(),
                spec: form(
                    "any",
                    vec![
                        ("uint", u(7)),
                        ("bytes", b(&[1, 2])),
                        ("text", t("ü")),
                        ("array", arr(vec![u(0), arr(vec![])])),
                        ("map", m(vec![("b", u(1)), ("aa", u(2))])),
                    ],
                ),
            }),
        ),
    ]
}

fn goal_fields() -> Vec<(&'static str, Value)> {
    vec![
        ("type", t("goal")),
        ("language", example().to_link()),
        ("spec", form("text", vec![("text", t("True"))])),
    ]
}

fn check_receipt_fields() -> Vec<(&'static str, Value)> {
    let receipt = example_check_receipt();
    vec![
        ("type", t("check_receipt")),
        ("construction", receipt.construction.to_link()),
        ("goal", receipt.goal.to_link()),
        ("checker", receipt.checker.to_link()),
        ("result", t("passed")),
        ("signed", b(&receipt.signed)),
    ]
}

fn check_run_fields() -> Vec<(&'static str, Value)> {
    let run = signed_v1::example_check_run();
    vec![
        ("type", t("check_run")),
        ("construction", run.construction.to_link()),
        ("goal", run.goal.to_link()),
        ("checker", run.checker.to_link()),
        ("verdict", t("passed")),
        ("signed", b(&run.signed)),
    ]
}

fn tool_fields() -> Vec<(&'static str, Value)> {
    let tool = signed_v1::example_tool();
    vec![
        ("type", t("tool")),
        ("role", t(&tool.role)),
        ("language", tool.language.to_link()),
        ("program", tool.program.to_link()),
        ("built_from", tool.built_from.to_link()),
        ("signed", b(&tool.signed)),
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
    let lo = named("a");
    let family = |name: Value, forms: Value| {
        m(vec![
            ("type", t("language_family")),
            ("name", name),
            ("forms", forms),
        ])
    };
    let language = |family: Value, prelude: Value| {
        m(vec![
            ("type", t("language")),
            ("family", family),
            ("prelude", prelude),
        ])
    };
    let fam = named("family");
    let construction = |extra: Vec<(&'static str, Value)>| {
        let mut fields = vec![
            ("type", t("construction")),
            ("term", form("text", vec![("text", t("t"))])),
        ];
        fields.extend(extra);
        m(fields)
    };
    vec![
        ("language family with an empty name", family(t(""), t("f"))),
        (
            "language family whose forms are bytes",
            family(t("x"), b(b"f")),
        ),
        (
            "language family without its forms",
            m(vec![("type", t("language_family")), ("name", t("x"))]),
        ),
        (
            "language whose family is a hash, not a link",
            language(mh(&fam), m(vec![("type", t("x/p"))])),
        ),
        (
            "language whose prelude is text, not a form",
            language(fam.to_link(), t("p")),
        ),
        (
            "language without its prelude",
            m(vec![("type", t("language")), ("family", fam.to_link())]),
        ),
        (
            "language in the old shape, a name and rules",
            m(vec![
                ("type", t("language")),
                ("name", t("x")),
                ("rules", b(b"r")),
            ]),
        ),
        (
            "goal whose language is a hash, not a link",
            m(with(goal_fields(), "language", mh(&lo))),
        ),
        (
            "goal whose language is a name",
            m(with(goal_fields(), "language", t("example"))),
        ),
        ("goal without its spec", m(without(goal_fields(), "spec"))),
        ("goal without its type", m(without(goal_fields(), "type"))),
        (
            "goal with an undefined key",
            m(with(goal_fields(), "note", t("hi"))),
        ),
        (
            "goal with a context, which links replace",
            m(with(goal_fields(), "context", arr(vec![]))),
        ),
        (
            "goal whose spec is text",
            m(with(goal_fields(), "spec", t("True"))),
        ),
        (
            "goal whose spec is a byte string",
            m(with(goal_fields(), "spec", b(b"True"))),
        ),
        (
            "goal whose spec has no type",
            m(with(goal_fields(), "spec", m(vec![("text", t("True"))]))),
        ),
        (
            "goal whose spec's type is empty",
            m(with(goal_fields(), "spec", m(vec![("type", t(""))]))),
        ),
        (
            "goal whose spec's type is a byte string",
            m(with(
                goal_fields(),
                "spec",
                m(vec![("type", b(b"example/text"))]),
            )),
        ),
        (
            "goal whose spec is a link",
            m(with(goal_fields(), "spec", lo.to_link())),
        ),
        ("unknown type", m(with(goal_fields(), "type", t("lemma")))),
        ("not a map", arr(vec![t("goal")])),
        (
            "construction with a goal, which it no longer names",
            construction(vec![("goal", lo.to_link())]),
        ),
        (
            "construction with holes, which its links replace",
            construction(vec![("holes", arr(vec![]))]),
        ),
        (
            "check receipt whose result is neither passed nor failed",
            m(with(check_receipt_fields(), "result", t("valid"))),
        ),
        (
            "check receipt whose checker is a hash, not a link",
            m(with(check_receipt_fields(), "checker", mh(&lo))),
        ),
        (
            "check receipt with a verdict, a check run's field, in place of its result",
            m(with(
                without(check_receipt_fields(), "result"),
                "verdict",
                t("passed"),
            )),
        ),
        (
            "check run with a result, a check receipt's field, in place of its verdict",
            m(with(
                without(check_run_fields(), "verdict"),
                "result",
                t("passed"),
            )),
        ),
        (
            "check run whose verdict is neither passed nor failed",
            m(with(check_run_fields(), "verdict", t("valid"))),
        ),
        (
            "tool with an empty role",
            m(with(tool_fields(), "role", t(""))),
        ),
        (
            "tool whose role is bytes, not text",
            m(with(tool_fields(), "role", b(b"checker"))),
        ),
        ("tool without its role", m(without(tool_fields(), "role"))),
        (
            "check receipt whose checker is a name",
            m(with(check_receipt_fields(), "checker", t("kernel"))),
        ),
        (
            "check receipt without its signed",
            m(without(check_receipt_fields(), "signed")),
        ),
        (
            "check receipt whose signed is a map, not a byte string",
            m(with(
                check_receipt_fields(),
                "signed",
                item(&example_check_receipt().signed),
            )),
        ),
        (
            "check receipt without its goal",
            m(without(check_receipt_fields(), "goal")),
        ),
        (
            "check receipt with an undefined key",
            m(with(
                check_receipt_fields(),
                "signer",
                t("did:web:example.org"),
            )),
        ),
        (
            "definition without its language",
            m(vec![
                ("type", t("definition")),
                ("body", form("text", vec![("text", t("x"))])),
            ]),
        ),
    ]
}

fn link_texts(o: &Object) -> Vec<String> {
    o.links().iter().map(Hash::to_string).collect()
}

fn object_vectors() -> Json {
    let mut out = Vec::new();
    for (name, object) in objects() {
        let bytes = object.encode();
        assert_eq!(Object::decode(&bytes).as_ref(), Ok(&object));
        assert_eq!(object.content_hash(), Hash::of(&bytes));
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "hash": object.content_hash().to_string(),
            "links": link_texts(&object),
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
        "description": "Objects (spec/core.md, Sections 3 and 4). A valid vector decodes as an object and re-encodes to the same bytes; `hash` is its content hash, the SHA-256 digest of those bytes, in its text representation, and `links` are the content hashes of its links, in the order they occur, without repeats. An invalid vector is well-formed in the encoding profile but is not a valid object, and MUST be rejected.",
        "vectors": out,
    })
}

fn envelopes() -> Vec<(&'static str, Envelope)> {
    let goal = example_goal();
    let solve = Envelope::new(
        nonce(),
        Payload::Call(Call::Solve(Solve::new(goal.clone()))),
    );
    let request = solve.request_hash();
    let complete = complete();
    let mut with_ext = Envelope::new(
        nonce(),
        Payload::Call(Call::Solve(Solve::new(goal.clone()))),
    );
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
    let figure_request =
        Envelope::new(nonce(), Payload::Call(Call::Solve(Solve::new(figure().1)))).request_hash();
    let (sorted_def, sort_def, _) = sort_and_its_goal();
    let (sorted_hash, sort_hash) = (sorted_def.content_hash(), sort_def.content_hash());
    let mut descending_hashes = vec![sort_hash, sorted_hash];
    descending_hashes.sort();
    descending_hashes.reverse();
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
        (
            "solve of a goal, carrying nothing",
            Envelope::new(nonce(), Payload::Call(Call::Solve(Solve::new(figure().1)))),
        ),
        (
            "response: missing, listing the definition the goal links",
            respond(figure_request, missing(vec![figure().0.content_hash()])),
        ),
        (
            "response: missing, listing two hashes in ascending order",
            respond(figure_request, missing(vec![sort_hash, sorted_hash])),
        ),
        (
            "response: missing, without a detail, to discard",
            respond(
                figure_request,
                Outcome::Failure(Failure {
                    reason: Reason::Missing,
                    detail: None,
                }),
            ),
        ),
        (
            "response: missing, an empty list, to discard",
            missing_with(figure_request, arr(vec![])),
        ),
        (
            "response: missing, hashes out of order, to discard",
            missing_with(figure_request, hashes_value(descending_hashes)),
        ),
        (
            "response: missing, a hash repeated, to discard",
            missing_with(figure_request, hashes_value(vec![sort_hash, sort_hash])),
        ),
        (
            "response: missing, a detail that isn't a list, to discard",
            missing_with(figure_request, mh(&sort_hash)),
        ),
        (
            "response: missing, a detail that isn't a list of hashes, to discard",
            missing_with(figure_request, arr(vec![t("Sorted")])),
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
        (
            "solve carrying the definition its goal links",
            Envelope::new(nonce(), Payload::Call(Call::Solve(sorted_solve()))),
        ),
        (
            "solve carrying a definition reached through another",
            Envelope::new(nonce(), Payload::Call(Call::Solve(sort_solve()))),
        ),
        (
            "response carrying the definitions its construction reaches",
            Envelope::new(nonce(), Payload::Response(sort_answer())),
        ),
    ]
}

/// The figure's goal, carrying the one object it links outside its language: `Sorted`.
fn sorted_solve() -> Solve {
    let (d, g, _, _) = figure();
    Solve::carrying(g, vec![Object::Definition(d)]).unwrap()
}

/// `sort`, a definition that links `Sorted`, and a goal that links only `sort`.
fn sort_and_its_goal() -> (Definition, Definition, Goal) {
    let (sorted, _, _, _) = figure();
    let sort = Definition {
        language: example(),
        body: form(
            "expr",
            vec![
                (
                    "text",
                    t("sort : List Nat -> List Nat, with Sorted (sort l)"),
                ),
                ("refs", arr(vec![sorted.content_hash().to_link()])),
            ],
        ),
    };
    let goal = Goal {
        language: example(),
        spec: form(
            "expr",
            vec![
                ("text", t("forall l, sort (sort l) = sort l")),
                ("refs", arr(vec![sort.content_hash().to_link()])),
            ],
        ),
    };
    (sorted, sort, goal)
}

/// A goal that links `sort`, carrying `sort` and `Sorted`, which only `sort` links.
fn sort_solve() -> Solve {
    let (sorted, sort, goal) = sort_and_its_goal();
    Solve::carrying(
        goal,
        vec![Object::Definition(sort), Object::Definition(sorted)],
    )
    .unwrap()
}

/// The answer to `sort_solve`'s goal sent bare: a construction that links `sort`, carrying `sort`
/// and `Sorted`, which only `sort` links.
fn sort_answer() -> Response {
    let (sorted, sort, proof) = sort_proof();
    let (_, _, goal) = sort_and_its_goal();
    let call = Envelope::new(nonce(), Payload::Call(Call::Solve(Solve::new(goal))));
    Response::carrying(
        call.request_hash(),
        Outcome::Object(Object::Construction(proof)),
        vec![Object::Definition(sorted), Object::Definition(sort)],
    )
    .unwrap()
}

/// A `solve` of `goal` whose `objects` are `objects`, in the order given.
fn solve_carrying(goal: Goal, objects: Vec<Object>) -> Value {
    let value = |o: Object| cbor::decode(&o.encode()).unwrap();
    m(vec![
        ("type", t("solve")),
        ("goal", value(Object::Goal(goal))),
        ("objects", arr(objects.into_iter().map(value).collect())),
    ])
}

/// A response to `request` whose `objects` are `objects`, in the order given.
fn response_carrying(result: Value, objects: Vec<Object>) -> Value {
    let value = |o: Object| cbor::decode(&o.encode()).unwrap();
    m(vec![
        ("type", t("response")),
        ("request", mh(&named("a call"))),
        ("result", result),
        ("objects", arr(objects.into_iter().map(value).collect())),
    ])
}

/// A construction that links `sort`, and so reaches `Sorted` through it.
fn sort_proof() -> (Definition, Definition, Construction) {
    let (sorted, sort, _) = sort_and_its_goal();
    let proof = Construction {
        term: form(
            "expr",
            vec![
                ("text", t("fun l => sort_sorted (sort l)")),
                ("refs", arr(vec![sort.content_hash().to_link()])),
            ],
        ),
    };
    (sorted, sort, proof)
}

fn invalid_responses() -> Vec<(&'static str, &'static str, Value)> {
    let (sorted, sort, proof) = sort_proof();
    let result = || cbor::decode(&Object::Construction(proof.clone()).encode()).unwrap();
    let sorted = || Object::Definition(sorted.clone());
    let sort = || Object::Definition(sort.clone());
    vec![
        (
            "response carrying an object its result doesn't reach",
            "invalid",
            response_carrying(result(), vec![sorted()]),
        ),
        (
            "response carrying an object twice",
            "invalid",
            response_carrying(result(), vec![sort(), sort()]),
        ),
        (
            "response carrying two objects out of order",
            "invalid",
            response_carrying(result(), descending(sort(), sorted())),
        ),
        (
            "response with an empty objects",
            "invalid",
            response_carrying(result(), vec![]),
        ),
        (
            "failure carrying an object",
            "invalid",
            response_carrying(
                m(vec![("type", t("failure")), ("reason", t("unsolved"))]),
                vec![sort()],
            ),
        ),
    ]
}

/// Two objects in descending order of content hash.
fn descending(a: Object, b: Object) -> Vec<Object> {
    if a.content_hash() > b.content_hash() {
        vec![a, b]
    } else {
        vec![b, a]
    }
}

fn invalid_solves() -> Vec<(&'static str, &'static str, Value)> {
    let (sorted, goal, _, _) = figure();
    let (sorted_again, sort, sort_goal) = sort_and_its_goal();
    let d = || Object::Definition(sorted.clone());
    let mut with_goal = vec![d(), Object::Goal(goal.clone())];
    with_goal.sort_by_key(|o| o.content_hash());
    vec![
        (
            "solve carrying an object its goal doesn't reach",
            "invalid",
            solve_carrying(goal.clone(), vec![Object::Definition(effect_signature())]),
        ),
        (
            "solve carrying its own goal",
            "invalid",
            solve_carrying(goal.clone(), with_goal),
        ),
        (
            "solve carrying an object twice",
            "invalid",
            solve_carrying(goal.clone(), vec![d(), d()]),
        ),
        (
            "solve carrying two objects out of order",
            "invalid",
            solve_carrying(
                sort_goal,
                descending(Object::Definition(sort), Object::Definition(sorted_again)),
            ),
        ),
        (
            "solve with an empty objects",
            "invalid",
            solve_carrying(goal, vec![]),
        ),
    ]
}

/// A `missing` failure listing `hashes`.
fn missing(hashes: Vec<Hash>) -> Outcome {
    Outcome::Failure(Failure::missing(hashes).unwrap())
}

/// `hashes` as an array of byte strings, in the order given.
fn hashes_value(hashes: Vec<Hash>) -> Value {
    arr(hashes.iter().map(mh).collect())
}

/// A `missing` failure whose detail is `detail`, whether or not it is a valid one.
fn missing_with(request: Hash, detail: Value) -> Envelope {
    respond(
        request,
        Outcome::Failure(Failure {
            reason: Reason::Missing,
            detail: Some(cbor::encode(&detail)),
        }),
    )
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
            match f.lacks() {
                Some(Ok(hashes)) => {
                    let hashes: Vec<String> = hashes.iter().map(|h| h.to_string()).collect();
                    vector["missing"] = json!(hashes)
                }
                Some(Err(_)) => vector["discard"] = json!(true),
                None => {}
            }
        }
        out.push(vector);
    }
    let solves = invalid_solves()
        .into_iter()
        .chain(invalid_responses())
        .map(|(name, error, payload)| (name, error, m(envelope_fields(payload))));
    for (name, error, value) in invalid_envelopes().into_iter().chain(solves) {
        let bytes = cbor::encode(&value);
        let got = Envelope::decode(&bytes);
        assert!(got.is_err(), "invalid envelope accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": error }));
    }
    json!({
        "description": "Messages (spec/core.md, Sections 5 and 6). A valid vector decodes as an envelope and re-encodes to the same bytes, and `request_hash` is the SHA-256 digest of its bytes. An invalid vector is well-formed in the encoding profile but is not a valid envelope, and MUST be rejected; `error` is `unsupported_version` if the only defect is the protocol version, and `invalid` otherwise. A valid response whose result is an `unsupported` failure gives in `not_understood` the requirements its detail lists (none if it has no detail), or has `discard` true if its detail does not conform to Section 5.3, so that a requester MUST discard it (Section 6.3). A valid response whose result is a `missing` failure gives in `missing` the content hashes its detail lists, or has `discard` true if it has no detail or its detail does not conform to Section 5.3.",
        "vectors": out,
    })
}

// --- Shared by the extensions. Every extension vector is a valid envelope under the core.

/// A call carrying `data` under `namespace`.
fn carrying(namespace: &str, data: Vec<u8>) -> Envelope {
    let mut envelope = Envelope::new(
        nonce(),
        Payload::Call(Call::Solve(Solve::new(example_goal()))),
    );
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
    write(&dir, "messages.json", message_vectors());
    write(&dir, "budget-v1.json", budget_v1::vectors());
    write(&dir, "deadline-v1.json", deadline_v1::vectors());
    write(&dir, "exchange-v1.json", exchange_v1::vectors());
    write(&dir, "exchange-v1-log.json", exchange_log::vectors());
    write(&dir, "execution-v1.json", execution_v1::vectors());
    write(&dir, "effects-v1.json", effects_v1::vectors());
    write(&dir, "signed-v1.json", signed_v1::vectors());
    write(
        &dir,
        "signed-v1-check-receipts.json",
        signed_v1::check_receipt_vectors(),
    );
    write(&dir, "signed-v1-tools.json", signed_v1::tool_vectors());
    write(&dir, "inclusion-v1.json", inclusion_v1::vectors());
    write(&dir, "jobs-v1.json", jobs_v1::vectors());
    write(&dir, "http.json", http::vectors());
    write(&dir, "lean4.json", lean4::vectors(&dir));
    write(&dir, "lean4-identity.json", lean4_identity::vectors(&dir));
    write(&dir, "reuse-v1.json", reuse_v1::vectors());
    write(&dir, "rocq.json", rocq::vectors());
    write(&dir, "verus.json", verus::vectors());
    write(&dir, "dafny.json", dafny::vectors());
    write(&dir, "bend2.json", bend2::vectors());
    write(&dir, "signatures.json", signatures::vectors());
}
