//! The `inclusion/v1` vectors.

use super::{arr, b, example_language, form, hex, m, mh, nonce, stated, t, with, without, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::inclusion::{self, Carried, Discard, Proof, Rejection, Request, NAMESPACE};
use cronch_protocol::{Call, Construction, Definition, Envelope, Goal, Hash, Solve};
use cronch_protocol::{Object, Outcome, Payload};
use serde_json::json;

/// `root` links to `partial`, whose term links to the goal `hole` and another goal; the spec of
/// `hole` links to `definition`, and every goal and definition links to `language`.
struct Tree {
    language: Object,
    definition: Object,
    hole: Object,
    partial: Object,
    root: Object,
}

/// A term of the example language: text, and the links it refers to.
fn term(text: &str, refs: Vec<Value>) -> Value {
    form("expr", vec![("text", t(text)), ("refs", arr(refs))])
}

fn tree() -> Tree {
    let language = example_language();
    let definition = Definition {
        language: language.content_hash(),
        body: form("text", vec![("text", t("Sorted : List Nat -> Prop"))]),
    };
    let hole_goal = Goal {
        language: language.content_hash(),
        spec: term(
            "forall l r, Sorted (merge l r)",
            vec![definition.content_hash().to_link()],
        ),
    };
    let partial = Construction {
        term: term(
            "mergeSort.induct ?0 ?1",
            vec![
                hole_goal.content_hash().to_link(),
                stated("forall l, mergeSort l ~ l").content_hash().to_link(),
            ],
        ),
    };
    let root = Construction {
        term: term(
            "?0 [3, 1, 2]",
            vec![Object::Construction(partial.clone())
                .content_hash()
                .to_link()],
        ),
    };
    Tree {
        language: Object::Language(language),
        definition: Object::Definition(definition),
        hole: Object::Goal(hole_goal),
        partial: Object::Construction(partial),
        root: Object::Construction(root),
    }
}

/// An item of a path: an object's encoding.
fn item(object: &Object) -> Value {
    b(&object.encode())
}

fn proof_value(path: Vec<Value>) -> Value {
    m(vec![("type", t("inclusion_proof")), ("path", arr(path))])
}

fn proof(chain: &[&Object]) -> Proof {
    Proof::from_chain(chain).unwrap()
}

fn proof_vector(name: &str, data: &[u8], subject: &Object, root: &Hash) -> Json {
    let outcome = Proof::decode(data).map_err(|_| "invalid").and_then(|p| {
        p.verify_root(&subject.content_hash(), root)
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

fn inclusion_proof_vectors(tree: &Tree) -> Vec<Json> {
    let Tree {
        language,
        definition,
        hole,
        partial,
        root,
    } = tree;
    let mut out = Vec::new();
    let uses_definition = Object::Construction(Construction {
        term: term("Sorted.nil", vec![definition.content_hash().to_link()]),
    });
    let valid: Vec<(&str, Vec<&Object>)> = vec![
        (
            "a definition that a construction's term links to",
            vec![&uses_definition, definition],
        ),
        ("a hole of a construction", vec![partial, hole]),
        ("the language of a goal", vec![hole, language]),
        (
            "a definition that a goal's spec links to",
            vec![hole, definition],
        ),
        ("a construction that a term links to", vec![root, partial]),
        (
            "three links: a construction, its hole, a definition its spec links to",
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
    let altered = Object::Construction(Construction {
        term: term(
            "mergeSort.induct ?0",
            vec![stated("forall l r, Sorted (merge r l)")
                .content_hash()
                .to_link()],
        ),
    });
    // The hole's content hash, as a byte string: a hash, but not a link.
    let as_bytes = Object::Construction(Construction {
        term: form(
            "expr",
            vec![
                ("text", t("mergeSort.induct ?0")),
                ("refs", arr(vec![mh(&hole.content_hash())])),
            ],
        ),
    });
    let as_bytes_proof = cbor::encode(&proof_value(vec![item(&as_bytes)]));
    assert_eq!(
        Proof::decode(&as_bytes_proof)
            .unwrap()
            .verify(&hole.content_hash()),
        Err(Rejection::NoLink(0))
    );
    let mut trailing = partial.encode();
    trailing.push(0);
    let invalid: Vec<(&str, Value, &Object, Hash, &str)> = vec![
        (
            "wrong root: a valid proof of inclusion in another object",
            proof_value(vec![item(partial)]),
            hole,
            root.content_hash(),
            "unproven",
        ),
        (
            "no link: the construction links to another hole",
            proof_value(vec![item(&altered)]),
            hole,
            altered.content_hash(),
            "unproven",
        ),
        (
            "no link: the hole's content hash as a byte string, not a link",
            proof_value(vec![item(&as_bytes)]),
            hole,
            as_bytes.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: the first object missing",
            proof_value(vec![item(partial), item(hole)]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: a middle object missing",
            proof_value(vec![item(root), item(hole)]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "truncated chain: the last object missing",
            proof_value(vec![item(root), item(partial)]),
            definition,
            root.content_hash(),
            "unproven",
        ),
        (
            "an object in the path as a nested item, not its encoding",
            proof_value(vec![cbor::decode(&partial.encode()).unwrap()]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "an encoding that is not an object",
            proof_value(vec![b(&cbor::encode(&m(vec![("type", t("lemma"))])))]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "an object's encoding with a trailing byte",
            proof_value(vec![b(&trailing)]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a path that is not an array",
            m(vec![
                ("type", t("inclusion_proof")),
                ("path", item(partial)),
            ]),
            hole,
            partial.content_hash(),
            "invalid",
        ),
        (
            "a proof with an undefined key",
            m(vec![
                ("type", t("inclusion_proof")),
                ("path", arr(vec![item(partial)])),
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
            proof_value(vec![item(&tree.partial)]),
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
                Payload::Call(Call::Solve(Solve::new(hole_goal.clone()))),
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
            carrying(Payload::Call(Call::Solve(Solve::new(hole_goal))), request),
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
