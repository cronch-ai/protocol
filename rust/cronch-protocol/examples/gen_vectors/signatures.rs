//! The common effect signatures (spec/signatures.md): their encodings and content hashes.

use super::{hex, m, t, Json};
use cronch_protocol::{Definition, Object};
use serde_json::json;

/// A signature: its name, its `cddl` lines, and its operations as (name, args, response, safety).
type Signature = (
    &'static str,
    &'static [&'static str],
    &'static [(&'static str, &'static str, &'static str, &'static str)],
);

const SIGNATURES: [Signature; 3] = [
    (
        "llm",
        &[
            r#"llm-message = { "role": "system" / "user" / "assistant", "content": tstr }"#,
            r#"llm-complete-args = { "model": tstr, "messages": [+ llm-message], "max_tokens": uint .ge 1 }"#,
            r#"llm-complete-response = { "content": tstr, "stop": "end" / "max_tokens" / "refused" }"#,
            r#"llm-generate-args = { "model": tstr, "messages": [+ llm-message], "schema": tstr, "max_tokens": uint .ge 1 }"#,
            r#"llm-generate-response = { "value": tstr, "stop": "end" } / { "stop": "max_tokens" / "refused" }"#,
        ],
        &[
            (
                "complete",
                "llm-complete-args",
                "llm-complete-response",
                "safe",
            ),
            (
                "generate",
                "llm-generate-args",
                "llm-generate-response",
                "safe",
            ),
        ],
    ),
    (
        "http",
        &[
            r#"http-field = [tstr, tstr]"#,
            r#"http-get-args = { "uri": tstr, "fields": [* http-field] }"#,
            r#"http-request-args = { "method": tstr, "uri": tstr, "fields": [* http-field], ? "content": bstr }"#,
            r#"http-response = { "status": uint .ge 100 .le 599, "fields": [* http-field], "content": bstr }"#,
        ],
        &[
            ("get", "http-get-args", "http-response", "safe"),
            ("request", "http-request-args", "http-response", "unsafe"),
        ],
    ),
    (
        "random",
        &[
            r#"random-bytes-args = { "length": uint .ge 1 .le 1024 }"#,
            r#"random-bytes-response = bstr"#,
        ],
        &[(
            "bytes",
            "random-bytes-args",
            "random-bytes-response",
            "safe",
        )],
    ),
];

const CHOICE: &str = r#"{"enum": ["approve", "reject", "escalate"]}"#;
const VERDICT: &str = r#"{"type": "object", "properties": {"verdict": {"enum": ["approve", "reject"]}, "confidence": {"type": "number", "minimum": 0, "maximum": 1}}, "required": ["verdict", "confidence"], "additionalProperties": false}"#;

/// Examples of `generate`'s check: (name, schema, value, whether the value is valid).
const GENERATE: [(&str, &str, &str, bool); 7] = [
    ("one of several options", CHOICE, r#""reject""#, true),
    ("an option not offered", CHOICE, r#""maybe""#, false),
    (
        "an object with its required fields",
        VERDICT,
        r#"{"verdict": "approve", "confidence": 0.9}"#,
        true,
    ),
    (
        "an object without a required field",
        VERDICT,
        r#"{"verdict": "approve"}"#,
        false,
    ),
    (
        "a number above its maximum",
        VERDICT,
        r#"{"verdict": "approve", "confidence": 1.5}"#,
        false,
    ),
    (
        "an object with a field the schema does not allow",
        VERDICT,
        r#"{"verdict": "approve", "confidence": 0.9, "note": "looks fine"}"#,
        false,
    ),
    ("text that is not JSON", CHOICE, "reject", false),
];

fn generate() -> Vec<Json> {
    GENERATE
        .iter()
        .map(|(name, schema, value, valid)| {
            let validator =
                jsonschema::draft202012::new(&serde_json::from_str(schema).unwrap()).unwrap();
            let got = serde_json::from_str(value).is_ok_and(|v| validator.is_valid(&v));
            assert_eq!(got, *valid, "{name}");
            json!({ "name": name, "schema": schema, "value": value, "valid": valid })
        })
        .collect()
}

/// The definition of the signature named `name`, in the effects language.
pub fn signature(name: &str) -> Definition {
    let (_, lines, operations) = SIGNATURES.iter().find(|(n, _, _)| *n == name).unwrap();
    let cddl: String = lines.iter().map(|l| format!("{l}\n")).collect();
    let operations = m(operations
        .iter()
        .map(|(op, args, response, safety)| {
            (
                *op,
                m(vec![
                    ("args", t(args)),
                    ("response", t(response)),
                    ("safety", t(safety)),
                ]),
            )
        })
        .collect());
    Definition {
        language: super::effects_language().content_hash(),
        body: m(vec![
            ("type", t("effects/signature")),
            ("cddl", t(&cddl)),
            ("operations", operations),
        ]),
    }
}

pub fn vectors() -> Json {
    let signatures: Vec<Json> = SIGNATURES
        .iter()
        .map(|(name, _, _)| {
            let definition = Object::Definition(signature(name));
            let bytes = definition.encode();
            assert_eq!(Object::decode(&bytes).unwrap(), definition, "{name}");
            json!({
                "name": name,
                "definition": hex(&bytes),
                "content_hash": definition.content_hash().to_string(),
            })
        })
        .collect();
    json!({
        "description": "The common effect signatures (spec/signatures.md). For each, `definition` is the hex of the encoding of the definition whose `language` links to the `effects` language of version 1 (its content hash is in `objects.json`), and whose `body` is the form `effects/signature` that its section gives; `content_hash` is its content hash, by which a grant and a perform name it. Its `cddl` is the text of the CDDL block of its section, with a line feed after each line. Each vector in `generate` is a `schema` and a `value` of a response to `llm`'s `generate`, both JSON text: `valid` is whether `value` is a JSON value valid against `schema`, that is, whether a runner resumes a machine with the response.",
        "signatures": signatures,
        "generate": generate(),
    })
}
