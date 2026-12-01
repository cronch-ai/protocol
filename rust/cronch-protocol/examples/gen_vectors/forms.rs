//! Forms (spec/core.md, "Forms").

use super::{b, hex, m, t, u};
use cronch_protocol::cbor;
use cronch_protocol::form::{form, Form};
use serde_json::{json, Value as Json};

fn vector(name: &str, bytes: &[u8]) -> Json {
    match form(bytes) {
        Ok(Form::Text) => json!({ "name": name, "hex": hex(bytes), "valid": true, "form": null }),
        Ok(Form::Typed { name: form, .. }) => {
            json!({ "name": name, "hex": hex(bytes), "valid": true, "form": form })
        }
        Err(_) => json!({ "name": name, "hex": hex(bytes), "valid": false }),
    }
}

pub fn vectors() -> Json {
    let typed = cbor::encode(&m(vec![("type", t("lean4/expr")), ("expr", u(0))]));
    let mut trailing = typed.clone();
    trailing.push(0x00);
    let unordered = {
        let mut bytes = vec![0xa2];
        bytes.extend(cbor::encode(&t("type")));
        bytes.extend(cbor::encode(&t("lean4/expr")));
        bytes.extend(cbor::encode(&t("expr")));
        bytes.extend(cbor::encode(&u(0)));
        bytes
    };
    let out = vec![
        vector("Lean text", "∀ (a b : Nat), a + b = b + a".as_bytes()),
        vector(
            "text that begins with an array's initial byte",
            &[0x80, b'x'],
        ),
        vector("an empty string", b""),
        vector("a typed form", &typed),
        vector(
            "a typed form with only its type",
            &cbor::encode(&m(vec![("type", t("verus/kernel"))])),
        ),
        vector(
            "a typed form without a type",
            &cbor::encode(&m(vec![("expr", u(0))])),
        ),
        vector(
            "a typed form whose type is a byte string",
            &cbor::encode(&m(vec![("type", b(b"lean4/expr"))])),
        ),
        vector("a typed form with a trailing byte", &trailing),
        vector("a typed form with its keys out of order", &unordered),
        vector("a truncated typed form", &typed[..typed.len() - 1]),
        vector("a lone map head", &[0xbf]),
    ];
    json!({
        "description": "Forms (spec/core.md, Section 7.1): the bytes of a `spec`, `term` or `body`. A valid vector is text, with `form` null, or a typed form, with `form` the text of its `type`. An invalid vector begins with a byte from 0xa0 to 0xbf but isn't a single item of the encoding profile that is a map whose `type` is a text string, and MUST be rejected.",
        "vectors": out,
    })
}
