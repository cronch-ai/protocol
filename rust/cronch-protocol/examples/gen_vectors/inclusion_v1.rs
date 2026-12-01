//! The `inclusion/v1` vectors.

use super::{
    arr, b, hex, hole, m, mh, named, nonce, ordered_pair, t, u, with, without, wrong_code, Json,
    LEAN,
};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::inclusion::{self, Carried, Discard, Proof, Rejection, Request, NAMESPACE};
use cronch_protocol::{Call, Construction, Definition, Envelope, Goal, Hash, Header, Holes};
use cronch_protocol::{Object, Outcome, Payload};
use serde_json::json;
use std::collections::BTreeSet;

/// `root` depends on `partial`, which has the hole `hole`, whose context has `definition`.
struct Tree {
    definition: Object,
    hole: Object,
    partial: Object,
    partial_goal: Object,
    root: Object,
}

fn tree() -> Tree {
    let definition = Definition {
        spec_lang: LEAN.into(),
        body: b"def Sorted : List Nat -> Prop".to_vec(),
        context: BTreeSet::new(),
    };
    let hole_goal = Goal {
        spec_lang: LEAN.into(),
        spec: b"Sorted (merge l r)".to_vec(),
        context: [definition.content_hash()].into_iter().collect(),
    };
    let partial_goal = hole("\u{2200} l, Sorted (mergeSort l)");
    let partial = Construction {
        goal: partial_goal.content_hash(),
        term: b"mergeSort.induct ?merge".to_vec(),
        holes: [hole_goal.clone(), hole("mergeSort l ~ l")]
            .into_iter()
            .collect(),
        deps: BTreeSet::new(),
    };
    let root = Construction {
        goal: hole("Sorted (mergeSort [3, 1, 2])").content_hash(),
        term: b"sorted_mergeSort [3, 1, 2]".to_vec(),
        holes: Holes::new(),
        deps: [partial.content_hash()].into_iter().collect(),
    };
    Tree {
        definition: Object::Definition(definition),
        hole: Object::Goal(hole_goal),
        partial: Object::Construction(partial),
        partial_goal: Object::Goal(partial_goal),
        root: Object::Construction(root),
    }
}

fn header_value(object: &Object) -> Value {
    cbor::decode(&object.header()).unwrap()
}

fn link_value(header: Value, field: &str) -> Value {
    m(vec![("header", header), ("field", t(field))])
}

fn proof_value(links: Vec<Value>) -> Value {
    m(vec![("type", t("inclusion_proof")), ("path", arr(links))])
}

fn proof(chain: &[&Object]) -> Proof {
    Proof::from_chain(chain).unwrap()
}

fn proof_vector(name: &str, data: &[u8], subject: &Object, root: &Hash) -> Json {
    let outcome = Proof::decode(data).map_err(|_| "invalid").and_then(|p| {
        p.verify_root(&Header::from(subject), root)
            .map_err(|_| "unproven")
    });
    let mut v = json!({
        "name": name,
        "kind": "proof",
        "hex": hex(data),
        "subject": hex(&subject.encode()),
        "root": root.to_string(),
        "valid": outcome.is_ok(),
    });
    if let Err(error) = outcome {
        v["error"] = json!(error);
    }
    v
}

fn construction_header(holes: Vec<Value>, deps: Vec<Value>) -> Value {
    m(vec![
        ("type", t("construction")),
        ("goal", mh(&named("goal"))),
        ("term", mh(&named("term"))),
        ("holes", arr(holes)),
        ("deps", arr(deps)),
    ])
}

fn inclusion_proof_vectors(tree: &Tree) -> Vec<Json> {
    let Tree {
        definition,
        hole,
        partial,
        partial_goal,
        root,
    } = tree;
    let mut out = Vec::new();
    let Object::Construction(uses_definition) = root.clone() else {
        unreachable!()
    };
    let uses_definition = Object::Construction(Construction {
        deps: [definition.content_hash()].into_iter().collect(),
        ..uses_definition
    });
    let valid: Vec<(&str, Vec<&Object>)> = vec![
        (
            "a definition among the dependencies",
            vec![&uses_definition, definition],
        ),
        ("a hole of a construction", vec![partial, hole]),
        ("the goal of a construction", vec![partial, partial_goal]),
        ("a definition in a goal's context", vec![hole, definition]),
        ("a construction among the dependencies", vec![root, partial]),
        (
            "three links: a dependency, a hole, a definition in its context",
            vec![root, partial, hole, definition],
        ),
        ("an empty path: the subject is the root", vec![partial]),
    ];
    for (name, chain) in valid {
        let (subject, first) = (chain[chain.len() - 1], chain[0]);
        let v = proof_vector(
            name,
            &proof(&chain).encode(),
            subject,
            &first.content_hash(),
        );
        assert_eq!(v["valid"], json!(true), "{name}");
        out.push(v);
    }
    let h = header_value;
    let altered = {
        let Object::Construction(mut c) = partial.clone() else {
            unreachable!()
        };
        c.holes = [
            self::hole("mergeSort l ~ l"),
            self::hole("Sorted (merge r l)"),
        ]
        .into_iter()
        .collect();
        Object::Construction(c)
    };
    let impossible = construction_header(vec![mh(&partial.content_hash())], vec![]);
    let impossible_root = Hash::of(&cbor::encode(&impossible));
    let mut spec_in_full = h(hole);
    if let Value::Map(entries) = &mut spec_in_full {
        for (k, v) in entries.iter_mut() {
            if k == b"spec" {
                *v = b(b"Sorted (merge l r)");
            }
        }
    }
    let (lo, hi) = ordered_pair();
    let wrong_code = wrong_code(&partial.content_hash());
    let invalid: Vec<(&str, Value, &Object, Hash, &str)> = vec![
        (
            "wrong root: a valid proof of inclusion in another object",
            proof_value(vec![link_value(h(partial), "holes")]),
            hole,
            root.content_hash(),
            "unproven",
        ),
        (
            "wrong hash: the header lists another hole",
            proof_value(vec![link_value(h(&altered), "holes")]),
            hole,
            altered.content_hash(),
            "unproven",
        ),
        (
            "wrong position: a hole stated as a dependency",
            proof_value(vec![link_value(h(partial), "deps")]),
            hole,
            partial.content_hash(),
            "unproven",
        ),
        (
            "wrong position: a hole stated as the goal",
            proof_value(vec![link_value(h(partial), "goal")]),
            hole,
            partial.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: the first link missing",
            proof_value(vec![
                link_value(h(partial), "holes"),
                link_value(h(hole), "context"),
            ]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: a middle link missing",
            proof_value(vec![
                link_value(h(root), "deps"),
                link_value(h(hole), "context"),
            ]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: the last link missing",
            proof_value(vec![
                link_value(h(root), "deps"),
                link_value(h(partial), "holes"),
            ]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "wrong kind: a construction among a header's holes",
            proof_value(vec![link_value(impossible, "holes")]),
            partial,
            impossible_root,
            "unproven",
        ),
        (
            "a link whose header is an object, not a header",
            proof_value(vec![link_value(spec_in_full, "context")]),
            definition,
            hole.content_hash(),
            "invalid",
        ),
        (
            "a field that the header's kind lacks: holes of a goal",
            proof_value(vec![link_value(h(hole), "holes")]),
            definition,
            hole.content_hash(),
            "invalid",
        ),
        (
            "a field that is not a reference field: term",
            proof_value(vec![link_value(h(partial), "term")]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a header with holes out of order",
            proof_value(vec![link_value(
                construction_header(vec![mh(&hi), mh(&lo)], vec![]),
                "holes",
            )]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a header hash with an unregistered algorithm code",
            proof_value(vec![link_value(
                construction_header(vec![], vec![b(&wrong_code)]),
                "deps",
            )]),
            partial,
            root.content_hash(),
            "invalid",
        ),
        (
            "a link without its field",
            proof_value(vec![m(vec![("header", h(partial))])]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a link with an undefined key",
            proof_value(vec![m(vec![
                ("header", h(partial)),
                ("field", t("holes")),
                ("index", u(0)),
            ])]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a proof with an undefined key",
            m(vec![
                ("type", t("inclusion_proof")),
                ("path", arr(vec![link_value(h(partial), "holes")])),
                ("root", mh(&partial.content_hash())),
            ]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a request where a proof is required",
            m(vec![
                ("type", t("inclusion_request")),
                ("root", mh(&partial.content_hash())),
            ]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
    ];
    for (name, value, subject, root, error) in invalid {
        let v = proof_vector(name, &cbor::encode(&value), subject, &root);
        assert_eq!(v["error"], json!(error), "{name}");
        out.push(v);
    }
    let data = cbor::encode(&proof_value(vec![link_value(
        construction_header(vec![mh(&partial.content_hash())], vec![]),
        "holes",
    )]));
    assert_eq!(
        Proof::decode(&data).unwrap().verify(&Header::from(partial)),
        Err(Rejection::WrongKind(0))
    );
    out
}

fn inclusion_request_vectors(tree: &Tree) -> Vec<Json> {
    let root = tree.root.content_hash();
    let request = Request { root };
    assert_eq!(Request::decode(&request.encode()), Ok(request));
    let mut out = vec![json!({
        "name": "request",
        "kind": "request",
        "hex": hex(&request.encode()),
        "root": root.to_string(),
        "valid": true,
    })];
    let fields = || vec![("type", t("inclusion_request")), ("root", mh(&root))];
    let invalid = [
        ("request without its root", m(without(fields(), "root"))),
        (
            "request with an undefined key",
            m(with(fields(), "path", arr(vec![]))),
        ),
        (
            "request whose root is text",
            m(with(fields(), "root", t(&root.to_string()))),
        ),
        (
            "request whose root is a byte short",
            m(with(fields(), "root", b(&root.to_multihash()[..33]))),
        ),
        (
            "proof where a request is required",
            proof_value(vec![link_value(header_value(&tree.partial), "holes")]),
        ),
    ];
    for (name, value) in invalid {
        let data = cbor::encode(&value);
        assert!(Request::decode(&data).is_err(), "{name}");
        out.push(json!({
            "name": name,
            "kind": "request",
            "hex": hex(&data),
            "valid": false,
            "error": "invalid",
        }));
    }
    out
}

fn inclusion_message_vectors(tree: &Tree) -> Vec<Json> {
    let Tree {
        definition,
        hole,
        partial,
        root,
        ..
    } = tree;
    let Object::Goal(hole_goal) = hole.clone() else {
        unreachable!()
    };
    let fetch = Request {
        root: root.content_hash(),
    }
    .fetch(nonce(), hole.content_hash());
    let respond = |result: Outcome, data: Vec<u8>| {
        let mut e = super::respond(fetch.request_hash(), result);
        e.ext.insert(NAMESPACE.into(), data);
        e
    };
    let carrying = |payload: Payload, data: Vec<u8>| {
        let mut e = Envelope::new(nonce(), payload);
        e.ext.insert(NAMESPACE.into(), data);
        e
    };
    let request = Request {
        root: root.content_hash(),
    }
    .encode();
    let to_hole = proof(&[root, partial, hole]).encode();
    let answer = respond(Outcome::Object(hole.clone()), to_hole.clone());
    assert_eq!(inclusion::included(&fetch, &answer), Ok(true));
    let messages: Vec<(&str, Envelope, Option<&Object>, Option<&str>)> = vec![
        (
            "fetch carrying a required request",
            fetch.clone(),
            None,
            None,
        ),
        ("response carrying a proof", answer, Some(root), None),
        (
            "solve carrying a proof that its goal is a hole",
            carrying(
                Payload::Call(Call::Solve(hole_goal.clone())),
                proof(&[partial, hole]).encode(),
            ),
            Some(partial),
            None,
        ),
        (
            "unsolicited object carrying a proof",
            carrying(
                Payload::Object(definition.clone()),
                proof(&[hole, definition]).encode(),
            ),
            Some(hole),
            None,
        ),
        (
            "fetch carrying a proof",
            carrying(
                Payload::Call(Call::Fetch(hole.content_hash())),
                proof(&[partial, hole]).encode(),
            ),
            None,
            Some("invalid"),
        ),
        (
            "solve carrying a request",
            carrying(Payload::Call(Call::Solve(hole_goal)), request),
            None,
            Some("invalid"),
        ),
        (
            "not_found carrying a proof",
            respond(Outcome::NotFound, proof(&[partial, hole]).encode()),
            None,
            Some("invalid"),
        ),
        (
            "extension data outside the encoding profile",
            carrying(
                Payload::Call(Call::Fetch(hole.content_hash())),
                vec![0x18, 0x17],
            ),
            None,
            Some("invalid"),
        ),
        (
            "response carrying a proof for another subject",
            respond(Outcome::Object(partial.clone()), to_hole),
            None,
            Some("unproven"),
        ),
        (
            "response carrying a proof of inclusion in another root",
            respond(
                Outcome::Object(hole.clone()),
                proof(&[partial, hole]).encode(),
            ),
            Some(root),
            Some("unproven"),
        ),
    ];
    let mut out = Vec::new();
    for (name, envelope, expected, error) in messages {
        let bytes = envelope.encode();
        assert_eq!(Envelope::decode(&bytes).as_ref(), Ok(&envelope), "{name}");
        let got = match inclusion::check(&envelope) {
            Err(Discard::Invalid(_)) => Some("invalid"),
            Err(Discard::Unproven(_)) => Some("unproven"),
            Err(Discard::Mismatch(_)) => unreachable!(),
            Ok(Carried::Proof(_, r)) if expected.is_some_and(|e| e.content_hash() != r) => {
                Some("unproven")
            }
            Ok(_) => None,
        };
        assert_eq!(got, error, "{name}");
        let mut v = json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": error.is_none(),
            "request_hash": envelope.request_hash().to_string(),
        });
        if let Some(root) = expected {
            v["root"] = json!(root.content_hash().to_string());
        }
        if let Some(error) = error {
            v["error"] = json!(error);
        }
        out.push(v);
    }
    out
}

pub fn vectors() -> Json {
    let tree = tree();
    let mut out = inclusion_proof_vectors(&tree);
    out.extend(inclusion_request_vectors(&tree));
    out.extend(inclusion_message_vectors(&tree));
    json!({
        "description": "The inclusion/v1 extension (spec/inclusion-v1.md). A `proof` vector is extension data, with the encoding of its `subject` and an expected `root`: a valid vector decodes as an inclusion-proof, re-encodes to the same bytes, and is valid for the subject with that root. A `request` vector is extension data: a valid vector decodes as an inclusion-request naming `root`, and re-encodes to the same bytes. A `message` vector is an envelope that conforms to spec/core.md, with its `request_hash`: a valid vector carries the inclusion/v1 data that Section 6 permits on it, and any proof is valid for its subject, with `root`, if given, as the expected root. An invalid vector MUST be rejected; `error` is `unproven` if the data is a well-formed proof that is invalid (Section 3.3), and `invalid` otherwise.",
        "vectors": out,
    })
}
