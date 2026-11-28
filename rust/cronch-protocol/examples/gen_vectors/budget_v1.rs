//! The `budget/v1` vectors.

use super::{arr, carrying, hex, lean_goal, m, mh, named, nonce, t, u, unhex, Json};
use cronch_protocol::budget::{self, Detail, Exhausted};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::{Budget, Call, Envelope, Failure, Outcome, Payload, Reason, Response};
use serde_json::json;
use std::collections::BTreeMap;

fn limits(entries: &[(&str, u64)]) -> BTreeMap<String, u64> {
    entries.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

/// A response to a stand-in request, whose result is a failure with `reason` and `detail`.
fn failing(reason: &str, detail: Option<Vec<u8>>) -> Envelope {
    Envelope::new(
        (16u8..32).collect(),
        Payload::Response(Response {
            request: named("a call with a budget"),
            result: Outcome::Failure(Failure {
                reason: Reason::Extension(reason.to_string()),
                detail,
            }),
        }),
    )
}

pub fn vectors() -> Json {
    let budget = |entries: &[(&str, u64)]| Budget::new(limits(entries)).unwrap();
    let valid = vec![
        ("a limit on calls", budget(&[("calls", 10)]), false),
        (
            "the three units this document defines",
            budget(&[("calls", 10), ("tokens", 200_000), ("micro-usd", 2_500_000)]),
            false,
        ),
        ("a critical budget", budget(&[("tokens", 1000)]), true),
        ("a zero limit: no calls", budget(&[("calls", 0)]), false),
        (
            "2^64 - 1, the largest limit",
            budget(&[("tokens", u64::MAX)]),
            false,
        ),
        (
            "a unit another extension defines",
            budget(&[("calls", 3), ("example-a/v1:credits", 40)]),
            false,
        ),
    ];
    let data = |l: Value| cbor::encode(&m(vec![("limits", l)]));
    let invalid: Vec<(&str, Vec<u8>)> = vec![
        ("no limits", data(m(vec![]))),
        ("without limits", cbor::encode(&m(vec![]))),
        ("limits as an array", data(arr(vec![t("calls"), u(10)]))),
        ("an amount as text", data(m(vec![("calls", t("10"))]))),
        ("a unit with a capital", data(m(vec![("Calls", u(10))]))),
        (
            "a unit that is a namespace",
            data(m(vec![("example-a/v1", u(10))])),
        ),
        (
            "a qualified unit with no name",
            data(m(vec![("example-a/v1:", u(10))])),
        ),
        (
            "a unit with an underscore",
            data(m(vec![("micro_usd", u(1))])),
        ),
        (
            "an undefined key",
            cbor::encode(&m(vec![
                ("limits", m(vec![("calls", u(1))])),
                ("scope", t("all")),
            ])),
        ),
        // `{"limits": {"calls": 10}}`, with the integer in one byte after the initial byte.
        (
            "data not in the encoding profile",
            unhex("a1666c696d697473a16563616c6c73180a"),
        ),
        (
            "data followed by another byte",
            [data(m(vec![("calls", u(1))])), vec![0]].concat(),
        ),
        ("empty data", vec![]),
    ];
    let mut out = Vec::new();
    for (name, budget, critical) in valid {
        let mut envelope = Envelope::new(nonce(), Payload::Call(Call::Solve(lean_goal())));
        budget.attach(&mut envelope, critical);
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(Budget::of(&decoded), Ok(Some(budget.clone())), "{name}");
        out.push(json!({
            "name": name,
            "kind": "call",
            "hex": hex(&bytes),
            "valid": true,
            "limits": budget.limits(),
        }));
    }
    for (name, data) in invalid {
        let bytes = carrying(budget::NAMESPACE, data).encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(Budget::of(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "call", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }

    let exhausted = |unit: &str, spent: Option<&[(&str, u64)]>| {
        Detail::Exhausted(Exhausted {
            unit: unit.into(),
            spent: spent.map(limits),
        })
    };
    let valid_details = vec![
        ("exhausted, without spent", exhausted("tokens", None)),
        (
            "exhausted, with spent",
            exhausted("calls", Some(&[("calls", 10), ("tokens", 5_000)])),
        ),
        (
            "unknown units, in order",
            Detail::UnknownUnits(
                ["micro-usd", "tokens", "example-a/v1:credits"]
                    .iter()
                    .map(|s| s.to_string())
                    .collect(),
            ),
        ),
    ];
    let units = |items: Vec<Value>| Some(cbor::encode(&m(vec![("units", arr(items))])));
    let invalid_details: Vec<(&str, &str, Option<Vec<u8>>)> = vec![
        ("exhausted, without a detail", budget::EXHAUSTED, None),
        (
            "unknown units, without a detail",
            budget::UNKNOWN_UNITS,
            None,
        ),
        (
            "exhausted, with a text detail",
            budget::EXHAUSTED,
            Some(b"out of tokens".to_vec()),
        ),
        (
            "exhausted, without unit",
            budget::EXHAUSTED,
            Some(cbor::encode(&m(vec![("spent", m(vec![("calls", u(1))]))]))),
        ),
        (
            "exhausted, with an empty spent",
            budget::EXHAUSTED,
            Some(cbor::encode(&m(vec![
                ("unit", t("calls")),
                ("spent", m(vec![])),
            ]))),
        ),
        (
            "exhausted, with an undefined key",
            budget::EXHAUSTED,
            Some(cbor::encode(&m(vec![
                ("unit", t("calls")),
                ("limit", u(1)),
            ]))),
        ),
        ("unknown units, none", budget::UNKNOWN_UNITS, units(vec![])),
        (
            "unknown units, out of order",
            budget::UNKNOWN_UNITS,
            units(vec![t("tokens"), t("calls")]),
        ),
        (
            "unknown units, with a repeat",
            budget::UNKNOWN_UNITS,
            units(vec![t("calls"), t("calls")]),
        ),
        (
            "unknown units, a hash among them",
            budget::UNKNOWN_UNITS,
            units(vec![mh(&named("calls"))]),
        ),
    ];
    for (name, detail) in valid_details {
        let envelope = failing(detail.failure().reason.as_str(), Some(detail.encode()));
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        let Payload::Response(r) = &decoded.payload else {
            unreachable!()
        };
        assert_eq!(Detail::of(&r.result), Ok(Some(detail.clone())), "{name}");
        let reason = detail.failure().reason.as_str().to_string();
        out.push(json!({
            "name": name, "kind": "failure", "hex": hex(&bytes), "valid": true, "reason": reason,
        }));
    }
    for (name, reason, detail) in invalid_details {
        let bytes = failing(reason, detail).encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        let Payload::Response(r) = &decoded.payload else {
            unreachable!()
        };
        assert!(Detail::of(&r.result).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "failure", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    json!({
        "description": "The budget/v1 extension. Every vector is a valid envelope under the core. A vector of kind `call` carries budget/v1 data in `ext`: for a valid vector, the data decodes, re-encodes to the same bytes, and states the limits `limits`. A vector of kind `failure` is a response whose result is a failure with one of the extension's reasons: for a valid vector, the `detail` decodes, matches the rule that `reason` names, and re-encodes to the same bytes. For an invalid vector, a receiver that implements the extension MUST discard the message; `error` is `invalid`.",
        "vectors": out,
    })
}
