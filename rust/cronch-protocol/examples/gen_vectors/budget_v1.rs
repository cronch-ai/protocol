use super::{arr, carrying, example_goal, hex, m, named, nonce, respond, t, u, unhex, Json};
use cronch_protocol::budget::{self, Detail, Exhausted};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::{Budget, Call, Envelope, Failure, Outcome, Payload, Reason, Solve};
use serde_json::json;
use std::collections::BTreeMap;

const CALLS: &str = budget::CALLS;
const TOKENS: &str = "example-a/v1:tokens";
const CREDITS: &str = "example-b/v1:credits";

fn limits(entries: &[(&str, u64)]) -> BTreeMap<String, u64> {
    entries.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

fn failing(reason: &str, detail: Option<Vec<u8>>) -> Envelope {
    respond(
        named("a call with a budget"),
        Outcome::Failure(Failure {
            reason: Reason::Extension(reason.to_string()),
            detail,
        }),
    )
}

pub fn vectors() -> Json {
    let budget = |entries: &[(&str, u64)]| Budget::new(limits(entries)).unwrap();
    use budget::Currency::{Dti, Iso4217};
    let euro_cents = budget::money(Iso4217("EUR"), 2).unwrap();
    let token = budget::money(Dti("X9J9K872S"), 18).unwrap();
    let valid: Vec<(&str, Budget, bool, &[&str])> = vec![
        ("a limit on calls", budget(&[(CALLS, 10)]), false, &[]),
        (
            "units other extensions define",
            budget(&[(CALLS, 10), (TOKENS, 200_000), (CREDITS, 40)]),
            false,
            &[],
        ),
        ("a required budget", budget(&[(TOKENS, 1000)]), true, &[]),
        (
            "a required unit",
            budget(&[(CALLS, 3), (TOKENS, 1000)]),
            false,
            &[TOKENS],
        ),
        (
            "required units, and a required budget",
            budget(&[(CALLS, 3), (TOKENS, 1000), (CREDITS, 40)]),
            true,
            &[CALLS, CREDITS],
        ),
        (
            "a limit in US dollars, in millionths",
            budget(&[(budget::MICRO_USD, 2_500_000)]),
            false,
            &[],
        ),
        (
            "limits in two currencies, one of them required",
            budget(&[(budget::MICRO_USD, 1_000_000), (&euro_cents, 90)]),
            false,
            &[budget::MICRO_USD],
        ),
        (
            "a limit in a digital token, in 10^-18",
            budget(&[(&token, 5_000_000_000_000_000)]),
            false,
            &[],
        ),
        ("a zero limit: no calls", budget(&[(CALLS, 0)]), false, &[]),
        (
            "2^64 - 1, the largest limit",
            budget(&[(TOKENS, u64::MAX)]),
            false,
            &[],
        ),
    ];
    let data = |l: Value| cbor::encode(&m(vec![("limits", l)]));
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
            "a currency code in capitals",
            data(m(vec![("budget/v1:iso4217_USD_e6", u(10))])),
            false,
        ),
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
            "critical units, which are now requirements",
            cbor::encode(&m(vec![
                ("limits", m(vec![(CALLS, u(1))])),
                ("critical", arr(vec![t(CALLS)])),
            ])),
            true,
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
    for (name, budget, required, units) in valid {
        let mut envelope = Envelope::new(
            nonce(),
            Payload::Call(Call::Solve(Solve::new(example_goal()))),
        );
        budget.attach(&mut envelope, required, units);
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(Budget::of(&decoded), Ok(Some(budget.clone())), "{name}");
        out.push(json!({
            "name": name,
            "kind": "call",
            "hex": hex(&bytes),
            "valid": true,
            "limits": budget.limits(),
            "required_units": budget.required_units(&decoded),
        }));
    }
    for (name, data, required) in invalid {
        let mut envelope = carrying(budget::NAMESPACE, data);
        if required {
            envelope.require(budget::NAMESPACE);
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
    ];
    let invalid_details: Vec<(&str, &str, Option<Vec<u8>>)> = vec![
        ("exhausted, without a detail", budget::EXHAUSTED, None),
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
        "description": "The budget/v1 extension. Every vector is a valid envelope under the core. A vector of kind `call` carries budget/v1 data in `ext`: for a valid vector, the data decodes, re-encodes to the same bytes, and states the limits `limits`, and `required_units` lists the units of the budget that the envelope's `required` lists. A vector of kind `failure` is a response whose result is a failure with the extension's reason: for a valid vector, the `detail` decodes, matches the rule that `reason` names, and re-encodes to the same bytes. For an invalid vector, a receiver that implements the extension MUST discard the message; `error` is `invalid`.",
        "vectors": out,
    })
}
