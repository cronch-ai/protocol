use super::{arr, carrying, hex, lean_goal, m, mh, named, nonce, t, u, unhex, Json};
use cronch_protocol::budget::{self, Detail, Exhausted};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::{Budget, Call, Envelope, Failure, Outcome, Payload, Reason, Response};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

const CALLS: &str = budget::CALLS;
const TOKENS: &str = "example-a/v1:tokens";
const CREDITS: &str = "example-b/v1:credits";

fn limits(entries: &[(&str, u64)]) -> BTreeMap<String, u64> {
    entries.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

fn units(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|s| s.to_string()).collect()
}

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
    let budget = |entries: &[(&str, u64)], critical: &[&str]| {
        Budget::new(limits(entries), units(critical)).unwrap()
    };
    let valid = vec![
        ("a limit on calls", budget(&[(CALLS, 10)], &[]), false),
        (
            "units other extensions define",
            budget(&[(CALLS, 10), (TOKENS, 200_000), (CREDITS, 40)], &[]),
            false,
        ),
        ("a critical budget", budget(&[(TOKENS, 1000)], &[]), true),
        (
            "a critical unit",
            budget(&[(CALLS, 3), (TOKENS, 1000)], &[TOKENS]),
            true,
        ),
        (
            "critical units, in order",
            budget(
                &[(CALLS, 3), (TOKENS, 1000), (CREDITS, 40)],
                &[CALLS, CREDITS],
            ),
            true,
        ),
        ("a zero limit: no calls", budget(&[(CALLS, 0)], &[]), false),
        (
            "2^64 - 1, the largest limit",
            budget(&[(TOKENS, u64::MAX)], &[]),
            false,
        ),
    ];
    let data = |l: Value| cbor::encode(&m(vec![("limits", l)]));
    let with_critical =
        |l: Value, c: Vec<Value>| cbor::encode(&m(vec![("limits", l), ("critical", arr(c))]));
    let invalid: Vec<(&str, Vec<u8>, bool)> = vec![
        ("no limits", data(m(vec![])), false),
        ("without limits", cbor::encode(&m(vec![])), false),
        (
            "limits as an array",
            data(arr(vec![t(CALLS), u(10)])),
            false,
        ),
        ("an amount as text", data(m(vec![(CALLS, t("10"))])), false),
        ("a bare unit", data(m(vec![("calls", u(10))])), false),
        (
            "a hyphenated bare unit",
            data(m(vec![("micro-usd", u(1))])),
            false,
        ),
        (
            "a unit with a capital",
            data(m(vec![("budget/v1:Calls", u(10))])),
            false,
        ),
        (
            "a unit that is a namespace",
            data(m(vec![("example-a/v1", u(10))])),
            false,
        ),
        (
            "a qualified unit with no name",
            data(m(vec![("example-a/v1:", u(10))])),
            false,
        ),
        (
            "an empty critical",
            with_critical(m(vec![(CALLS, u(1))]), vec![]),
            true,
        ),
        (
            "a critical unit without a limit",
            with_critical(m(vec![(CALLS, u(1))]), vec![t(TOKENS)]),
            true,
        ),
        (
            "critical units out of order",
            with_critical(
                m(vec![(CALLS, u(1)), (TOKENS, u(1))]),
                vec![t(TOKENS), t(CALLS)],
            ),
            true,
        ),
        (
            "a critical unit repeated",
            with_critical(m(vec![(CALLS, u(1))]), vec![t(CALLS), t(CALLS)]),
            true,
        ),
        (
            "critical units in a budget that isn't critical",
            with_critical(m(vec![(CALLS, u(1))]), vec![t(CALLS)]),
            false,
        ),
        (
            "an undefined key",
            cbor::encode(&m(vec![
                ("limits", m(vec![(CALLS, u(1))])),
                ("scope", t("all")),
            ])),
            false,
        ),
        // `{"limits": {"budget/v1:calls": 10}}`, with 10 in two bytes rather than one.
        (
            "data not in the encoding profile",
            unhex("a1666c696d697473a16f6275646765742f76313a63616c6c73180a"),
            false,
        ),
        (
            "data followed by another byte",
            [data(m(vec![(CALLS, u(1))])), vec![0]].concat(),
            false,
        ),
        ("empty data", vec![], false),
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
            "critical": budget.critical(),
        }));
    }
    for (name, data, critical) in invalid {
        let mut envelope = carrying(budget::NAMESPACE, data);
        if critical {
            envelope.critical.insert(budget::NAMESPACE.to_string());
        }
        let bytes = envelope.encode();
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
        ("exhausted, without spent", exhausted(TOKENS, None)),
        (
            "exhausted, with spent",
            exhausted(CALLS, Some(&[(CALLS, 10), (TOKENS, 5_000)])),
        ),
        (
            "unknown units, in order",
            Detail::UnknownUnits(units(&[CALLS, TOKENS, CREDITS])),
        ),
    ];
    let unit_list = |items: Vec<Value>| Some(cbor::encode(&m(vec![("units", arr(items))])));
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
            Some(cbor::encode(&m(vec![("spent", m(vec![(CALLS, u(1))]))]))),
        ),
        (
            "exhausted, with an empty spent",
            budget::EXHAUSTED,
            Some(cbor::encode(&m(vec![
                ("unit", t(CALLS)),
                ("spent", m(vec![])),
            ]))),
        ),
        (
            "exhausted, with an undefined key",
            budget::EXHAUSTED,
            Some(cbor::encode(&m(vec![("unit", t(CALLS)), ("limit", u(1))]))),
        ),
        (
            "unknown units, none",
            budget::UNKNOWN_UNITS,
            unit_list(vec![]),
        ),
        (
            "unknown units, out of order",
            budget::UNKNOWN_UNITS,
            unit_list(vec![t(TOKENS), t(CALLS)]),
        ),
        (
            "unknown units, with a repeat",
            budget::UNKNOWN_UNITS,
            unit_list(vec![t(CALLS), t(CALLS)]),
        ),
        (
            "unknown units, a hash among them",
            budget::UNKNOWN_UNITS,
            unit_list(vec![mh(&named(CALLS))]),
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
        "description": "The budget/v1 extension. Every vector is a valid envelope under the core. A vector of kind `call` carries budget/v1 data in `ext`: for a valid vector, the data decodes, re-encodes to the same bytes, and states the limits `limits` and the critical units `critical`. A vector of kind `failure` is a response whose result is a failure with one of the extension's reasons: for a valid vector, the `detail` decodes, matches the rule that `reason` names, and re-encodes to the same bytes. For an invalid vector, a receiver that implements the extension MUST discard the message; `error` is `invalid`. A budget with critical units is invalid in an envelope whose `critical` does not list budget/v1.",
        "vectors": out,
    })
}
