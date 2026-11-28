//! The `reuse/v1` vectors.

use super::{arr, b, envelope_fields, hex, hole, lean_goal, m, mh, named, nonce, t, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::reuse::{self, Lookup, Matches};
use cronch_protocol::{Budget, Call, Construction, Envelope, Holes, Object, Outcome, Payload};
use cronch_protocol::{Goal, Response};
use serde_json::json;
use std::collections::BTreeSet;

fn respond(request: &Envelope, result: Outcome) -> Envelope {
    Envelope::new(
        (16u8..32).collect(),
        Payload::Response(Response {
            request: request.request_hash(),
            result,
        }),
    )
}

/// A goal in the stand-in language of the example in reuse-v1.md, Section 2.
fn renamed() -> Goal {
    Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: "\u{2200} (x y : Nat), x + y = y + x".as_bytes().to_vec(),
        context: BTreeSet::new(),
    }
}

pub fn vectors() -> Json {
    // The identity hash a normalization that renames bound variables would give both goals.
    let identity = reuse::identity_hash(&lean_goal());
    let lookup = Lookup { identity }.envelope(nonce());
    let mut with_budget = Lookup { identity }.envelope(nonce());
    let calls = [("calls".to_string(), 0)].into_iter().collect();
    Budget::new(calls).unwrap().attach(&mut with_budget, false);
    let constructions: BTreeSet<_> = [
        Construction {
            goal: renamed().content_hash(),
            term: b"Nat.add_comm".to_vec(),
            holes: Holes::new(),
            deps: BTreeSet::new(),
        },
        Construction {
            goal: lean_goal().content_hash(),
            term: b"Nat.rec ?base ?step".to_vec(),
            holes: [hole("\u{2200} b, 0 + b = b + 0")].into_iter().collect(),
            deps: BTreeSet::new(),
        },
    ]
    .iter()
    .map(Construction::content_hash)
    .collect();
    let found = Matches {
        constructions: constructions.clone(),
    };
    let none = Matches {
        constructions: BTreeSet::new(),
    };
    let valid = vec![
        ("a lookup", lookup.clone()),
        ("a lookup with a budget", with_budget),
        (
            "matches: two constructions",
            respond(&lookup, found.to_outcome()),
        ),
        ("matches: none", respond(&lookup, none.to_outcome())),
    ];

    let (lo, hi) = {
        let mut pair = [named("a"), named("b")];
        pair.sort();
        (pair[0], pair[1])
    };
    let mut wrong_code = lo.to_multihash();
    wrong_code[0] = 0x13;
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
                ("spec_lang", t("lean4@4.35.0")),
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
                        cbor::decode(&Object::Goal(renamed()).encode()).unwrap()
                    ]),
                ),
            ]),
        ),
        (
            "a reuse/v1 result that this document does not define",
            result(vec![
                ("type", t("reuse/v1:found")),
                ("constructions", arr(vec![])),
            ]),
        ),
    ];

    let fetch = Envelope::new(nonce(), Payload::Call(Call::Fetch(identity)));
    let construction = Object::Construction(Construction {
        goal: renamed().content_hash(),
        term: b"Nat.add_comm".to_vec(),
        holes: Holes::new(),
        deps: BTreeSet::new(),
    });
    let exchanges = vec![
        (
            "matches in answer to a lookup",
            &lookup,
            respond(&lookup, found.to_outcome()),
            None,
        ),
        (
            "a failure in answer to a lookup",
            &lookup,
            respond(
                &lookup,
                Outcome::Failure(cronch_protocol::Failure {
                    reason: cronch_protocol::Reason::Refused,
                    detail: None,
                }),
            ),
            None,
        ),
        (
            "matches in answer to a fetch",
            &fetch,
            respond(&fetch, found.to_outcome()),
            Some("mismatch"),
        ),
        (
            "a construction in answer to a lookup",
            &lookup,
            respond(&lookup, Outcome::Object(construction)),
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
        match &decoded.payload {
            Payload::Call(c) => {
                v["identity"] = json!(Lookup::of(c).unwrap().unwrap().identity.to_string());
            }
            Payload::Response(r) => {
                let matches = Matches::of(&r.result).unwrap().unwrap();
                let list: Vec<String> = matches
                    .constructions
                    .iter()
                    .map(|h| h.to_string())
                    .collect();
                v["constructions"] = json!(list);
            }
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
        let got = reuse::accept(request, r);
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
        "description": "The reuse/v1 extension. Every vector is a valid envelope under the core. A vector of kind `message` is a message whose payload or result is the extension's: for a valid vector, it decodes, re-encodes to the same bytes, has the request hash `request_hash`, and states the identity hash `identity` (a lookup) or the content hashes `constructions` (matches); for an invalid vector, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the call in `request`: for a valid vector, the requester accepts it; for an invalid vector, the requester MUST discard it, and `error` is `mismatch`.",
        "vectors": out,
    })
}
