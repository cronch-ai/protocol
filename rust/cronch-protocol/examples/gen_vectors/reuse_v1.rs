use super::{
    arr, b, complete, envelope_fields, example_goal, hex, m, mh, named, nonce, ordered_pair,
    partial, respond, stated, t, wrong_code, Json,
};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::reuse::{self, Found, Lookup, Matches, Receipts};
use cronch_protocol::Goal;
use cronch_protocol::{Budget, Call, Construction, Envelope, Object, Outcome, Payload};
use serde_json::json;
use std::collections::BTreeSet;

fn renamed_goal() -> Goal {
    stated("forall x y, x + y = y + x")
}

pub fn vectors() -> Json {
    // Under a normalization that renames bound variables, both goals have this identity hash.
    let identity = example_goal().content_hash();
    let lookup = Lookup { identity }.envelope(nonce());
    let mut with_budget = Lookup { identity }.envelope(nonce());
    let calls = [(cronch_protocol::budget::CALLS.to_string(), 0)]
        .into_iter()
        .collect();
    Budget::new(calls)
        .unwrap()
        .attach(&mut with_budget, false, &[]);
    let constructions: BTreeSet<_> = [complete(), partial()]
        .iter()
        .map(Construction::content_hash)
        .collect();
    let found = Matches {
        constructions: constructions.clone(),
    };
    let none = Matches {
        constructions: BTreeSet::new(),
    };
    let asked = Receipts {
        construction: complete().content_hash(),
        goal: example_goal().content_hash(),
        checker: super::checker().content_hash(),
    };
    let receipts = asked.envelope(nonce());
    let found_receipts = |list: BTreeSet<cronch_protocol::Hash>| {
        respond(
            receipts.request_hash(),
            Found { receipts: list }.to_outcome(),
        )
    };
    let two_receipts: BTreeSet<_> = [
        super::example_check_receipt(),
        cronch_protocol::signed::sign_check_receipt(
            asked.construction,
            asked.goal,
            asked.checker,
            cronch_protocol::CheckResult::Failed,
            &super::signed_v1::ed25519_1(),
        )
        .unwrap(),
    ]
    .into_iter()
    .map(|r| Object::CheckReceipt(r).content_hash())
    .collect();
    let valid = vec![
        ("a lookup", lookup.clone()),
        ("a request for check receipts", receipts.clone()),
        (
            "found: two check receipts",
            found_receipts(two_receipts.clone()),
        ),
        ("found: none", found_receipts(BTreeSet::new())),
        ("a lookup with a budget", with_budget),
        (
            "matches: two constructions",
            respond(lookup.request_hash(), found.to_outcome()),
        ),
        (
            "matches: none",
            respond(lookup.request_hash(), none.to_outcome()),
        ),
    ];

    let (lo, hi) = ordered_pair();
    let wrong_code = wrong_code(&lo);
    let call = |entries: Vec<(&str, Value)>| m(envelope_fields(m(entries)));
    let result = |entries: Vec<(&str, Value)>| {
        call(vec![
            ("type", t("response")),
            ("request", mh(&named("a lookup"))),
            ("result", m(entries)),
        ])
    };
    let invalid: Vec<(&str, Value)> = vec![
        (
            "lookup without identity",
            call(vec![("type", t(reuse::LOOKUP))]),
        ),
        (
            "lookup whose identity is text",
            call(vec![
                ("type", t(reuse::LOOKUP)),
                ("identity", t(&lo.to_string())),
            ]),
        ),
        (
            "lookup whose identity has another algorithm code",
            call(vec![
                ("type", t(reuse::LOOKUP)),
                ("identity", b(&wrong_code)),
            ]),
        ),
        (
            "lookup with an undefined key",
            call(vec![
                ("type", t(reuse::LOOKUP)),
                ("identity", mh(&lo)),
                (
                    "language",
                    super::example_language().content_hash().to_link(),
                ),
            ]),
        ),
        (
            "a reuse/v1 call that this document does not define",
            call(vec![("type", t("reuse/v1:find")), ("identity", mh(&lo))]),
        ),
        (
            "matches out of order",
            result(vec![
                ("type", t(reuse::MATCHES)),
                ("constructions", arr(vec![mh(&hi), mh(&lo)])),
            ]),
        ),
        (
            "matches with a repeat",
            result(vec![
                ("type", t(reuse::MATCHES)),
                ("constructions", arr(vec![mh(&lo), mh(&lo)])),
            ]),
        ),
        (
            "matches without constructions",
            result(vec![("type", t(reuse::MATCHES))]),
        ),
        (
            "matches whose constructions are objects",
            result(vec![
                ("type", t(reuse::MATCHES)),
                (
                    "constructions",
                    arr(vec![
                        cbor::decode(&Object::Goal(renamed_goal()).encode()).unwrap()
                    ]),
                ),
            ]),
        ),
        (
            "a reuse/v1 result that this document does not define",
            result(vec![
                ("type", t("reuse/v1:other")),
                ("constructions", arr(vec![])),
            ]),
        ),
        (
            "receipts without checker",
            call(vec![
                ("type", t(reuse::RECEIPTS)),
                ("construction", mh(&lo)),
                ("goal", mh(&hi)),
            ]),
        ),
        (
            "receipts whose checker is a link",
            call(vec![
                ("type", t(reuse::RECEIPTS)),
                ("construction", mh(&lo)),
                ("goal", mh(&hi)),
                ("checker", lo.to_link()),
            ]),
        ),
        (
            "found out of order",
            result(vec![
                ("type", t(reuse::FOUND)),
                ("receipts", arr(vec![mh(&hi), mh(&lo)])),
            ]),
        ),
        (
            "found with a repeat",
            result(vec![
                ("type", t(reuse::FOUND)),
                ("receipts", arr(vec![mh(&lo), mh(&lo)])),
            ]),
        ),
        (
            "found whose receipts are named constructions",
            result(vec![
                ("type", t(reuse::FOUND)),
                ("constructions", arr(vec![mh(&lo)])),
            ]),
        ),
    ];

    let found_matches = Matches {
        constructions: constructions.clone(),
    };
    let fetch = Envelope::new(nonce(), Payload::Call(Call::Fetch(identity)));
    let construction = Object::Construction(complete());
    let exchanges = vec![
        (
            "matches in answer to a lookup",
            &lookup,
            respond(lookup.request_hash(), found.to_outcome()),
            None,
        ),
        (
            "a failure in answer to a lookup",
            &lookup,
            respond(
                lookup.request_hash(),
                Outcome::Failure(cronch_protocol::Failure {
                    reason: cronch_protocol::Reason::Refused,
                    detail: None,
                }),
            ),
            None,
        ),
        (
            "found in answer to a request for check receipts",
            &receipts,
            found_receipts(two_receipts.clone()),
            None,
        ),
        (
            "found in answer to a lookup",
            &lookup,
            respond(
                lookup.request_hash(),
                Found {
                    receipts: two_receipts,
                }
                .to_outcome(),
            ),
            Some("mismatch"),
        ),
        (
            "matches in answer to a request for check receipts",
            &receipts,
            respond(receipts.request_hash(), found_matches.to_outcome()),
            Some("mismatch"),
        ),
        (
            "matches in answer to a fetch",
            &fetch,
            respond(fetch.request_hash(), found.to_outcome()),
            Some("mismatch"),
        ),
        (
            "a construction in answer to a lookup",
            &lookup,
            respond(lookup.request_hash(), Outcome::Object(construction)),
            Some("mismatch"),
        ),
    ];

    let mut out = Vec::new();
    for (name, envelope) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(decoded, envelope, "{name}");
        reuse::check(&decoded).unwrap();
        let mut v = json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        });
        let texts = |set: &BTreeSet<cronch_protocol::Hash>| -> Vec<String> {
            set.iter().map(|h| h.to_string()).collect()
        };
        match &decoded.payload {
            Payload::Call(c) => match Receipts::of(c).unwrap() {
                Some(r) => {
                    v["construction"] = json!(r.construction.to_string());
                    v["goal"] = json!(r.goal.to_string());
                    v["checker"] = json!(r.checker.to_string());
                }
                None => {
                    v["identity"] = json!(Lookup::of(c).unwrap().unwrap().identity.to_string());
                }
            },
            Payload::Response(r) => match Found::of(&r.result).unwrap() {
                Some(f) => v["receipts"] = json!(texts(&f.receipts)),
                None => {
                    let matches = Matches::of(&r.result).unwrap().unwrap();
                    v["constructions"] = json!(texts(&matches.constructions));
                }
            },
            Payload::Object(_) => unreachable!(),
        }
        out.push(v);
    }
    for (name, value) in invalid {
        let bytes = cbor::encode(&value);
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(reuse::check(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "message", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    for (name, request, response, error) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let got = match &request.payload {
            Payload::Call(c) if Receipts::of(c).unwrap().is_some() => {
                reuse::accept_receipts(request, r).map(|_| ())
            }
            _ => reuse::accept(request, r).map(|_| ()),
        };
        assert_eq!(got.is_ok(), error.is_none(), "{name}: {got:?}");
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
    json!({
        "description": "The reuse/v1 extension. Every vector is a valid envelope under the core. A vector of kind `message` is a message whose payload or result is the extension's: for a valid vector, it decodes, re-encodes to the same bytes, has the request hash `request_hash`, and states the identity hash `identity` (a lookup), the content hashes `construction`, `goal` and `checker` (a request for check receipts), the content hashes `constructions` (matches), or the content hashes `receipts` (found); for an invalid vector, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the call in `request`: for a valid vector, the requester accepts it; for an invalid vector, the requester MUST discard it, and `error` is `mismatch`.",
        "vectors": out,
    })
}
