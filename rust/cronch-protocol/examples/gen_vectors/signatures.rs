//! The common effect signatures (spec/signatures.md): their encodings and content hashes.

use super::{hex, m, t, Json};
use cronch_protocol::{cbor, Definition, Object};
use serde_json::json;
use std::collections::BTreeSet;

/// A signature: its name, its `cddl` lines, and its operations as (name, args, response, safety).
type Signature = (
    &'static str,
    &'static [&'static str],
    &'static [(&'static str, &'static str, &'static str, &'static str)],
);

const SIGNATURES: [Signature; 3] = [
    (
        "model",
        &[
            r#"model-message = { "role": "system" / "user" / "assistant", "content": tstr }"#,
            r#"model-complete-args = { "model": tstr, "messages": [+ model-message], "max_tokens": uint .ge 1 }"#,
            r#"model-complete-response = { "content": tstr, "stop": "end" / "max_tokens" / "refused" }"#,
        ],
        &[(
            "complete",
            "model-complete-args",
            "model-complete-response",
            "safe",
        )],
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

pub fn vectors() -> Json {
    let signatures: Vec<Json> = SIGNATURES
        .iter()
        .map(|(name, lines, operations)| {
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
            let body = cbor::encode(&m(vec![
                ("type", t("effects/signature")),
                ("cddl", t(&cddl)),
                ("operations", operations),
            ]));
            let definition = Object::Definition(Definition {
                spec_lang: "effects@1".into(),
                body,
                context: BTreeSet::new(),
            });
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
        "description": "The common effect signatures (spec/signatures.md). For each, `definition` is the hex of the encoding of the definition whose `spec_lang` is `effects@1`, whose `body` is the typed form `effects/signature` that its section gives, and whose `context` is empty; `content_hash` is its content hash, by which a grant and a perform name it. Its `cddl` is the text of the CDDL block of its section, with a line feed after each line.",
        "signatures": signatures,
    })
}
