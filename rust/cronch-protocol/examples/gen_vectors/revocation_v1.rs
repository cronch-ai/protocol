//! The `revocation/v1` vectors.

use super::{add_comm, b, envelope_fields, hex, hole, lean_goal, m, mh, named, nonce};
use super::{respond, t, u, unhex, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::revocation::{self, Checkpoint, Evidence, Grounds, LogCall, LogResult};
use cronch_protocol::revocation::{Revocation, RevocationData};
use cronch_protocol::{signed, Construction, Definition, Envelope, Goal, Hash, Header};
use cronch_protocol::{Call, Object, Outcome, Payload};
use serde_json::json;
use std::collections::BTreeSet;

/// The private keys of <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>, tests 1 and 2: an
/// issuer, and the log's operator.
const ISSUER: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const OPERATOR: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";
/// Test 3's: a witness.
const WITNESS: &str = "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7";

const ORIGIN: &str = "log.example.org/revocations";

fn secret(hex: &str) -> [u8; 32] {
    unhex(hex).try_into().unwrap()
}

fn object_hex(o: &Object) -> String {
    hex(&o.encode())
}

fn header(o: &Object) -> Header {
    Header::decode(&o.header()).unwrap()
}

/// The objects of the taint vectors: a definition, a goal in its context, a construction of that
/// goal with a hole and a dependency, the dependency and its goal, and a goal whose context
/// refers to an object the vectors do not include.
fn objects() -> Vec<(&'static str, Object)> {
    let definition = Definition {
        spec_lang: "lean4@4.35.0".into(),
        body: b"def double (n : Nat) : Nat := n + n".to_vec(),
        context: BTreeSet::new(),
    };
    let goal = Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: b"\xe2\x88\x80 n, double n = 2 * n".to_vec(),
        context: [definition_hash(&definition)].into_iter().collect(),
    };
    let dep_goal = lean_goal();
    let dep = add_comm(dep_goal.content_hash());
    let hole = hole("\u{2200} n, n + n = 2 * n");
    let construction = Construction {
        goal: goal.content_hash(),
        term: b"fun n => ?h n".to_vec(),
        holes: [hole.clone()].into_iter().collect(),
        deps: [dep.content_hash()].into_iter().collect(),
    };
    let elsewhere = Goal {
        spec_lang: "lean4@4.35.0".into(),
        spec: b"Elsewhere.lemma".to_vec(),
        context: [named("held nowhere")].into_iter().collect(),
    };
    vec![
        ("definition", Object::Definition(definition)),
        ("goal", Object::Goal(goal)),
        ("construction", Object::Construction(construction)),
        ("hole", Object::Goal(hole)),
        ("dependency", Object::Construction(dep)),
        ("dependency's goal", Object::Goal(dep_goal)),
        ("goal in another context", Object::Goal(elsewhere)),
    ]
}

fn definition_hash(d: &Definition) -> Hash {
    d.content_hash()
}

fn revocation_value(r: &Revocation) -> Value {
    cbor::decode(&r.encode()).unwrap()
}

/// `value`, a map, with `key` set to `v`, or removed if `v` is None, in canonical key order.
fn with(value: &Value, key: &str, v: Option<Value>) -> Value {
    let Value::Map(entries) = value else {
        unreachable!()
    };
    let mut entries: Vec<(Vec<u8>, Value)> = entries
        .iter()
        .filter(|(k, _)| k != key.as_bytes())
        .map(|(k, v)| (k.clone(), cbor::decode(&cbor::encode(v)).unwrap()))
        .collect();
    if let Some(v) = v {
        entries.push((key.as_bytes().to_vec(), v));
    }
    entries.sort_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    Value::Map(entries)
}

/// The vectors of revocations, valid or not, and the log entries that the other vectors share.
fn revocation_vectors(objects: &[(&str, Object)]) -> (Vec<Json>, Vec<Vec<u8>>) {
    let issuer = secret(ISSUER);
    let hash = |name: &str| {
        objects
            .iter()
            .find(|(n, _)| *n == name)
            .unwrap()
            .1
            .content_hash()
    };
    let plain = revocation::revoke(
        &issuer,
        hash("dependency"),
        "The construction relies on a checker defect.".into(),
        None,
    );
    let grounded = revocation::revoke(
        &issuer,
        hash("construction"),
        "The dependency is rejected by lean4@4.35.0.".into(),
        Some(Grounds {
            name: revocation::REJECTED.into(),
            evidence: vec![hash("dependency")],
        }),
    );
    let contradicted = revocation::revoke(
        &issuer,
        hash("definition"),
        "A construction of False cites the definition.".into(),
        Some(Grounds {
            name: revocation::CONTRADICTION.into(),
            evidence: vec![named("a construction of False that cites the definition")],
        }),
    );
    let longest = revocation::revoke(&issuer, hash("definition"), "x".repeat(1024), None);
    let by_operator = revocation::revoke(
        &secret(OPERATOR),
        hash("hole"),
        "Revoked by the log's operator.".into(),
        None,
    );
    let valid = [
        ("a revocation of a construction", &plain),
        ("a revocation with grounds", &grounded),
        ("a revocation with contradiction grounds", &contradicted),
        ("a reason of 1024 bytes", &longest),
        ("a revocation by another issuer", &by_operator),
    ];

    let base = revocation_value(&plain);
    let resign = |value: Value| {
        // Re-sign a well-formed but altered revocation, so only the alteration makes it invalid.
        let mut unsigned = with(&value, "signature", None);
        let mut bytes = revocation::PREFIX.to_vec();
        bytes.extend_from_slice(&cbor::encode(&unsigned));
        let signature = sign(&issuer, &bytes);
        unsigned = with(&unsigned, "signature", Some(b(&signature)));
        unsigned
    };
    let mut flipped = plain.signature;
    flipped[0] ^= 1;
    let without_prefix = {
        let unsigned = with(&base, "signature", None);
        sign(&issuer, &cbor::encode(&unsigned))
    };
    let signed_v1_prefix = {
        let mut bytes = signed::PREFIX.to_vec();
        bytes.extend_from_slice(&cbor::encode(&with(&base, "signature", None)));
        sign(&issuer, &bytes)
    };
    let grounds = |name: &str, evidence: Vec<Value>| {
        Some(m(vec![
            ("name", t(name)),
            ("evidence", Value::Array(evidence)),
        ]))
    };
    let unordered = {
        let Value::Map(mut entries) = cbor::decode(&plain.encode()).unwrap() else {
            unreachable!()
        };
        entries.reverse();
        cbor::encode(&Value::Map(entries))
    };
    let invalid: Vec<(&str, Vec<u8>)> = vec![
        (
            "a signature that does not verify",
            cbor::encode(&with(&base, "signature", Some(b(&flipped)))),
        ),
        (
            "a signature over the encoding without the prefix",
            cbor::encode(&with(&base, "signature", Some(b(&without_prefix)))),
        ),
        (
            "a signature with the prefix of signed/v1",
            cbor::encode(&with(&base, "signature", Some(b(&signed_v1_prefix)))),
        ),
        (
            "an empty reason",
            cbor::encode(&resign(with(&base, "reason", Some(t(""))))),
        ),
        (
            "a reason of 1025 bytes",
            cbor::encode(&resign(with(&base, "reason", Some(t(&"x".repeat(1025)))))),
        ),
        (
            "a reason that is a byte string",
            cbor::encode(&resign(with(&base, "reason", Some(b(b"compromised"))))),
        ),
        (
            "without revoked",
            cbor::encode(&resign(with(&base, "revoked", None))),
        ),
        (
            "a revoked hash that is text",
            cbor::encode(&resign(with(
                &base,
                "revoked",
                Some(t(&hash("dependency").to_string())),
            ))),
        ),
        (
            "an undefined key",
            cbor::encode(&resign(with(&base, "time", Some(u(1_764_547_200))))),
        ),
        (
            "a type other than revocation",
            cbor::encode(&resign(with(&base, "type", Some(t("revocation/v1"))))),
        ),
        (
            "grounds with no evidence",
            cbor::encode(&resign(with(
                &base,
                "grounds",
                grounds(revocation::REJECTED, vec![]),
            ))),
        ),
        (
            "grounds whose name is not an extension name",
            cbor::encode(&resign(with(
                &base,
                "grounds",
                grounds("rejected", vec![mh(&hash("dependency"))]),
            ))),
        ),
        (
            "an issuer of 31 bytes",
            cbor::encode(&with(&base, "issuer", Some(b(&plain.issuer.0[..31])))),
        ),
        (
            "a signature of 63 bytes",
            cbor::encode(&with(&base, "signature", Some(b(&plain.signature[..63])))),
        ),
        ("keys out of canonical order", unordered),
        ("an entry that is not a map", cbor::encode(&t("revoked"))),
    ];

    let mut out = Vec::new();
    for (name, r) in valid {
        let bytes = r.encode();
        assert_eq!(revocation::valid(&bytes).as_ref(), Some(r), "{name}");
        out.push(json!({
            "name": name,
            "kind": "revocation",
            "hex": hex(&bytes),
            "valid": true,
            "revoked": r.revoked.to_string(),
            "issuer": hex(&r.issuer.0),
            "signed_bytes": hex(&r.signed_bytes()),
        }));
    }
    for (name, bytes) in &invalid {
        assert!(revocation::valid(bytes).is_none(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "revocation", "hex": hex(bytes), "valid": false,
        }));
    }
    let entries = vec![
        plain.encode(),
        grounded.encode(),
        invalid[0].1.clone(),
        by_operator.encode(),
        longest.encode(),
        invalid[15].1.clone(),
        revocation::revoke(
            &issuer,
            named("held nowhere"),
            "An object outside these vectors.".into(),
            None,
        )
        .encode(),
    ];
    (out, entries)
}

fn sign(secret_key: &[u8; 32], message: &[u8]) -> [u8; 64] {
    use ed25519_dalek::{Signer, SigningKey};
    SigningKey::from_bytes(secret_key).sign(message).to_bytes()
}

fn digests(proof: &[[u8; 32]]) -> Json {
    json!(proof.iter().map(|d| hex(d)).collect::<Vec<_>>())
}

fn log_vectors(entries: &[Vec<u8>]) -> Vec<Json> {
    let n = entries.len();
    let roots: Vec<_> = (0..=n).map(|k| revocation::root(&entries[..k])).collect();
    let mut inclusion = Vec::new();
    for size in 1..=n {
        for index in 0..size {
            let proof = revocation::inclusion_proof(&entries[..size], index).unwrap();
            assert!(revocation::verify_inclusion(
                &entries[index],
                index as u64,
                size as u64,
                &proof,
                &roots[size],
            ));
            inclusion.push(json!({"index": index, "size": size, "proof": digests(&proof)}));
        }
    }
    let mut consistency = Vec::new();
    for second in 0..=n {
        for first in 0..=second {
            let proof = revocation::consistency_proof(&entries[..second], first).unwrap();
            assert!(revocation::verify_consistency(
                first as u64,
                second as u64,
                &proof,
                &roots[first],
                &roots[second],
            ));
            consistency.push(json!({"first": first, "second": second, "proof": digests(&proof)}));
        }
    }
    let mut out = vec![json!({
        "name": "a log of seven entries, two of them not valid revocations",
        "kind": "log",
        "entries": entries.iter().map(|e| hex(e)).collect::<Vec<_>>(),
        "valid_entries": entries.iter().map(|e| revocation::valid(e).is_some()).collect::<Vec<_>>(),
        "roots": roots.iter().map(|r| hex(r)).collect::<Vec<_>>(),
        "inclusion": inclusion,
        "consistency": consistency,
    })];

    // Proofs that must not verify.
    let proof = revocation::inclusion_proof(entries, 2).unwrap();
    let mut tampered = proof.clone();
    tampered[0][0] ^= 1;
    let mut longer = proof.clone();
    longer.push(roots[1]);
    let bad_inclusion: Vec<(&str, usize, usize, Vec<[u8; 32]>)> = vec![
        ("an inclusion proof with a changed digest", 2, n, tampered),
        ("an inclusion proof for another index", 3, n, proof.clone()),
        (
            "an inclusion proof for another size",
            2,
            n - 1,
            proof.clone(),
        ),
        ("an inclusion proof with an extra digest", 2, n, longer),
        (
            "an inclusion proof with a digest missing",
            2,
            n,
            proof[1..].to_vec(),
        ),
    ];
    for (name, index, size, proof) in bad_inclusion {
        assert!(!revocation::verify_inclusion(
            &entries[2],
            index as u64,
            size as u64,
            &proof,
            &roots[size],
        ));
        out.push(json!({
            "name": name, "kind": "inclusion", "entry": hex(&entries[2]), "index": index,
            "size": size, "root": hex(&roots[size]), "proof": digests(&proof), "valid": false,
        }));
    }
    let proof = revocation::consistency_proof(entries, 3).unwrap();
    let mut tampered = proof.clone();
    tampered[1][31] ^= 1;
    let bad_consistency: Vec<(&str, usize, usize, Vec<[u8; 32]>)> = vec![
        ("a consistency proof with a changed digest", 3, n, tampered),
        (
            "a consistency proof for another first size",
            4,
            n,
            proof.clone(),
        ),
        (
            "a consistency proof with a digest missing",
            3,
            n,
            proof[1..].to_vec(),
        ),
        (
            "a non-empty consistency proof between equal sizes",
            n,
            n,
            vec![roots[n]],
        ),
        ("an empty consistency proof from size 3", 3, n, vec![]),
    ];
    for (name, first, second, proof) in bad_consistency {
        assert!(!revocation::verify_consistency(
            first as u64,
            second as u64,
            &proof,
            &roots[first],
            &roots[second],
        ));
        out.push(json!({
            "name": name, "kind": "consistency", "first": first, "second": second,
            "first_root": hex(&roots[first]), "second_root": hex(&roots[second]),
            "proof": digests(&proof), "valid": false,
        }));
    }
    out
}

/// The checkpoint of `entries`, signed by the operator.
fn checkpoint_note(entries: &[Vec<u8>]) -> String {
    let text = Checkpoint {
        origin: ORIGIN.into(),
        size: entries.len() as u64,
        root: revocation::root(entries),
    }
    .text();
    revocation::sign_checkpoint(&text, ORIGIN, &secret(OPERATOR))
}

fn checkpoint_vectors(entries: &[Vec<u8>]) -> Vec<Json> {
    let operator = signed::public_key(&secret(OPERATOR));
    let checkpoint = Checkpoint {
        origin: ORIGIN.into(),
        size: entries.len() as u64,
        root: revocation::root(entries),
    };
    let text = checkpoint.text();
    let note = checkpoint_note(entries);
    let signature_line = |text: &str, name: &str, key: &str| {
        let signed = revocation::sign_checkpoint(text, name, &secret(key));
        signed[text.len() + 1..].to_string()
    };
    let note_of = |text: &str, lines: &[String]| format!("{text}\n{}", lines.concat());
    let empty = Checkpoint {
        origin: ORIGIN.into(),
        size: 0,
        root: revocation::root(&[]),
    }
    .text();
    let witnessed = note_of(
        &text,
        &[
            signature_line(&text, "witness.example.org", WITNESS),
            signature_line(&text, ORIGIN, OPERATOR),
        ],
    );
    let valid: Vec<(&str, String)> = vec![
        ("a checkpoint", note.clone()),
        (
            "a checkpoint of an empty log",
            note_of(&empty, &[signature_line(&empty, ORIGIN, OPERATOR)]),
        ),
        ("a checkpoint with a witness's signature first", witnessed),
    ];
    let custom = |text: &str| note_of(text, &[signature_line(text, ORIGIN, OPERATOR)]);
    let root64 = revocation::base64(&checkpoint.root);
    let size = entries.len();
    let mut flipped = note.clone().into_bytes();
    let at = note.len() - 3;
    flipped[at] = if flipped[at] == b'A' { b'B' } else { b'A' };
    let invalid: Vec<(&str, String)> = vec![
        (
            "signed by another key under the origin",
            note_of(&text, &[signature_line(&text, ORIGIN, ISSUER)]),
        ),
        (
            "signed only by a witness",
            note_of(
                &text,
                &[signature_line(&text, "witness.example.org", WITNESS)],
            ),
        ),
        (
            "a signature that does not verify",
            String::from_utf8(flipped).unwrap(),
        ),
        (
            "another origin",
            custom(&format!("log.example.net/revocations\n{size}\n{root64}\n")),
        ),
        (
            "a size with a leading zero",
            custom(&format!("{ORIGIN}\n0{size}\n{root64}\n")),
        ),
        (
            "an extension line",
            custom(&format!("{ORIGIN}\n{size}\n{root64}\nextra\n")),
        ),
        (
            "a root of 31 bytes",
            custom(&format!(
                "{ORIGIN}\n{size}\n{}\n",
                revocation::base64(&checkpoint.root[..31])
            )),
        ),
        (
            "a root in base64url",
            custom(&format!(
                "{ORIGIN}\n{size}\n{}\n",
                root64.replace('+', "-").replace('/', "_")
            )),
        ),
        ("no signature lines", format!("{text}\n")),
        (
            "no final newline",
            note.strip_suffix('\n').unwrap().to_string(),
        ),
    ];
    let mut out = Vec::new();
    for (name, note) in valid {
        let got = revocation::verify_checkpoint(&note, ORIGIN, &operator).expect(name);
        out.push(json!({
            "name": name, "kind": "checkpoint", "note": note, "origin": ORIGIN,
            "key": hex(&operator.0), "valid": true, "size": got.size, "root": hex(&got.root),
        }));
    }
    for (name, note) in invalid {
        assert!(
            revocation::verify_checkpoint(&note, ORIGIN, &operator).is_none(),
            "accepted: {name}"
        );
        out.push(json!({
            "name": name, "kind": "checkpoint", "note": note, "origin": ORIGIN,
            "key": hex(&operator.0), "valid": false,
        }));
    }
    out
}

fn taint_vectors(objects: &[(&str, Object)]) -> Vec<Json> {
    let hash = |name: &str| {
        objects
            .iter()
            .find(|(n, _)| *n == name)
            .unwrap()
            .1
            .content_hash()
    };
    let headers: Vec<(Hash, Header)> = objects
        .iter()
        .map(|(_, o)| (o.content_hash(), header(o)))
        .collect();
    let header_of = |h: &Hash| headers.iter().find(|(k, _)| k == h).map(|(_, v)| v.clone());
    let cases: Vec<(&str, Vec<Hash>)> = vec![
        ("nothing revoked", vec![]),
        ("a definition revoked", vec![hash("definition")]),
        ("a dependency revoked", vec![hash("dependency")]),
        ("a hole revoked", vec![hash("hole")]),
        ("a construction's goal revoked", vec![hash("goal")]),
        (
            "a dependency's goal revoked",
            vec![hash("dependency's goal")],
        ),
        (
            "an object that is not held revoked",
            vec![named("held nowhere")],
        ),
        (
            "two objects revoked",
            vec![hash("hole"), hash("dependency's goal")],
        ),
    ];
    cases
        .into_iter()
        .map(|(name, revoked)| {
            let revoked: BTreeSet<Hash> = revoked.into_iter().collect();
            let tainted: Vec<String> = objects
                .iter()
                .filter(|(_, o)| revocation::tainted(&o.content_hash(), header_of, &revoked))
                .map(|(_, o)| o.content_hash().to_string())
                .collect();
            json!({
                "name": name,
                "kind": "taint",
                "objects": objects.iter().map(|(_, o)| object_hex(o)).collect::<Vec<_>>(),
                "revoked": revoked.iter().map(Hash::to_string).collect::<Vec<_>>(),
                "tainted": tainted,
            })
        })
        .collect()
}

fn message_vectors(entries: &[Vec<u8>], objects: &[(&str, Object)]) -> Vec<Json> {
    let call = |c: LogCall| Envelope::new(nonce(), Payload::Call(c.to_call()));
    let log = || ORIGIN.to_string();
    let latest = call(LogCall::Latest { log: log() });
    let entries_call = call(LogCall::Entries {
        log: log(),
        start: 2,
        end: 9,
    });
    let inclusion = call(LogCall::Inclusion {
        log: log(),
        index: 3,
        size: 7,
    });
    let consistency = call(LogCall::Consistency {
        log: log(),
        first: 3,
        second: 7,
    });
    let empty_consistency = call(LogCall::Consistency {
        log: log(),
        first: 0,
        second: 0,
    });
    let note = checkpoint_note(entries);
    let checkpoint = LogResult::Checkpoint(note.clone()).to_outcome();
    let entries_result = LogResult::Entries(entries[2..].to_vec()).to_outcome();
    let inclusion_result = LogResult::Inclusion {
        entry: entries[3].clone(),
        proof: revocation::inclusion_proof(entries, 3).unwrap(),
    }
    .to_outcome();
    let consistency_result =
        LogResult::Consistency(revocation::consistency_proof(entries, 3).unwrap()).to_outcome();

    // A fetch answered with a tainted object, and the evidence of its taint.
    let dependency = objects
        .iter()
        .find(|(n, _)| *n == "dependency")
        .unwrap()
        .1
        .clone();
    let fetch = Envelope::new(
        nonce(),
        Payload::Call(Call::Fetch(dependency.content_hash())),
    );
    let evidence = Evidence {
        log: log(),
        index: 0,
        size: entries.len() as u64,
        entry: entries[0].clone(),
        proof: revocation::inclusion_proof(entries, 0).unwrap(),
    };
    let other_note = {
        let text = Checkpoint {
            origin: "a.example.org/revocations".into(),
            size: 0,
            root: revocation::root(&[]),
        }
        .text();
        revocation::sign_checkpoint(&text, "a.example.org/revocations", &secret(ISSUER))
    };
    let with_data = |envelope: Envelope, data: &RevocationData| {
        let mut envelope = envelope;
        envelope
            .ext
            .insert(revocation::NAMESPACE.into(), data.encode());
        envelope
    };
    let fetched = with_data(
        respond(fetch.request_hash(), Outcome::Object(dependency.clone())),
        &RevocationData {
            checkpoints: vec![note.clone(), other_note.clone()],
            evidence: vec![evidence.clone()],
        },
    );
    let solve = Envelope::new(nonce(), Payload::Call(Call::Solve(lean_goal())));
    let solved = with_data(
        respond(
            solve.request_hash(),
            Outcome::Object(Object::Construction(add_comm(lean_goal().content_hash()))),
        ),
        &RevocationData {
            checkpoints: vec![note.clone()],
            evidence: vec![],
        },
    );

    let valid: Vec<(&str, Envelope)> = vec![
        ("a latest", latest.clone()),
        ("an entries", entries_call.clone()),
        ("an inclusion", inclusion.clone()),
        ("a consistency", consistency.clone()),
        (
            "a consistency between equal sizes",
            empty_consistency.clone(),
        ),
        (
            "a checkpoint, in answer",
            respond(latest.request_hash(), checkpoint.clone()),
        ),
        (
            "entries, fewer than asked for",
            respond(entries_call.request_hash(), entries_result.clone()),
        ),
        (
            "an inclusion proof",
            respond(inclusion.request_hash(), inclusion_result.clone()),
        ),
        (
            "a consistency proof",
            respond(consistency.request_hash(), consistency_result.clone()),
        ),
        (
            "an empty consistency proof",
            respond(
                empty_consistency.request_hash(),
                LogResult::Consistency(vec![]).to_outcome(),
            ),
        ),
        (
            "an unknown log",
            respond(
                latest.request_hash(),
                Outcome::Failure(revocation::unknown_log()),
            ),
        ),
        (
            "out of range",
            respond(
                inclusion.request_hash(),
                Outcome::Failure(revocation::out_of_range()),
            ),
        ),
        (
            "a construction, with the checkpoint it was checked against",
            solved,
        ),
        (
            "a tainted object, with the evidence of its taint",
            fetched.clone(),
        ),
    ];

    let call_map = |kind: &str, entries: Vec<(&str, Value)>| {
        let mut all = vec![("type", t(kind))];
        all.extend(entries);
        m(envelope_fields(m(all)))
    };
    let response_to = |request: &Envelope, result: Value| {
        m(envelope_fields(m(vec![
            ("type", t("response")),
            ("request", mh(&request.request_hash())),
            ("result", result),
        ])))
    };
    let result_map = |kind: &str, entries: Vec<(&str, Value)>| {
        let mut all = vec![("type", t(kind))];
        all.extend(entries);
        m(all)
    };
    let invalid: Vec<(&str, Value)> = vec![
        (
            "a latest without a log",
            call_map(revocation::LATEST, vec![]),
        ),
        (
            "a log that is a byte string",
            call_map(revocation::LATEST, vec![("log", b(ORIGIN.as_bytes()))]),
        ),
        (
            "an entries whose end is its start",
            call_map(
                revocation::ENTRIES,
                vec![("log", t(ORIGIN)), ("start", u(3)), ("end", u(3))],
            ),
        ),
        (
            "an inclusion whose index is its size",
            call_map(
                revocation::INCLUSION,
                vec![("log", t(ORIGIN)), ("index", u(7)), ("size", u(7))],
            ),
        ),
        (
            "a consistency whose first is more than its second",
            call_map(
                revocation::CONSISTENCY,
                vec![("log", t(ORIGIN)), ("first", u(5)), ("second", u(4))],
            ),
        ),
        (
            "a latest with an undefined key",
            call_map(revocation::LATEST, vec![("log", t(ORIGIN)), ("size", u(7))]),
        ),
        (
            "a revocation/v1 call that this document does not define",
            call_map("revocation/v1:append", vec![("log", t(ORIGIN))]),
        ),
        (
            "a proof with a digest of 31 bytes",
            response_to(
                &consistency,
                result_map(
                    revocation::CONSISTENCY,
                    vec![("proof", Value::Array(vec![b(&[0; 31])]))],
                ),
            ),
        ),
        (
            "a checkpoint that is a byte string",
            response_to(
                &latest,
                result_map(
                    revocation::CHECKPOINT,
                    vec![("checkpoint", b(note.as_bytes()))],
                ),
            ),
        ),
        (
            "an inclusion without its entry",
            response_to(
                &inclusion,
                result_map(revocation::INCLUSION, vec![("proof", Value::Array(vec![]))]),
            ),
        ),
        (
            "an unknown log, with a detail",
            response_to(
                &latest,
                m(vec![
                    ("type", t("failure")),
                    ("reason", t(revocation::UNKNOWN_LOG)),
                    ("detail", b(ORIGIN.as_bytes())),
                ]),
            ),
        ),
        (
            "out of range, with a detail",
            response_to(
                &inclusion,
                m(vec![
                    ("type", t("failure")),
                    ("reason", t(revocation::OUT_OF_RANGE)),
                    ("detail", b(b"size 7 not published")),
                ]),
            ),
        ),
    ];
    let data = |d: RevocationData| d.encode();
    let mut wrong_proof = evidence.clone();
    wrong_proof.proof[0][0] ^= 1;
    let mut wrong_size = evidence.clone();
    wrong_size.size -= 1;
    let mut other_index = evidence.clone();
    other_index.index = 1;
    other_index.entry = entries[1].clone();
    other_index.proof = revocation::inclusion_proof(entries, 1).unwrap();
    let raw_data = |entries: Vec<(&str, Value)>| cbor::encode(&m(entries));
    let evidence_value = |e: &Evidence| {
        m(vec![
            ("log", t(&e.log)),
            ("index", u(e.index)),
            ("size", u(e.size)),
            ("entry", b(&e.entry)),
            (
                "proof",
                Value::Array(e.proof.iter().map(|d| b(d)).collect()),
            ),
        ])
    };
    let mut sorted_notes = [note.clone(), other_note.clone()];
    sorted_notes.sort_by_key(|n| cbor::encode(&t(n)));
    let invalid_data: Vec<(&str, Vec<u8>)> = vec![
        (
            "evidence whose inclusion proof does not verify",
            data(RevocationData {
                checkpoints: vec![note.clone()],
                evidence: vec![wrong_proof],
            }),
        ),
        (
            "evidence naming a size with no checkpoint",
            data(RevocationData {
                checkpoints: vec![note.clone()],
                evidence: vec![wrong_size],
            }),
        ),
        (
            "evidence with no checkpoint of its log",
            data(RevocationData {
                checkpoints: vec![other_note.clone()],
                evidence: vec![evidence.clone()],
            }),
        ),
        (
            "two checkpoints of the same log",
            data(RevocationData {
                checkpoints: vec![note.clone(), checkpoint_note(&entries[..3])],
                evidence: vec![],
            }),
        ),
        (
            "a checkpoint that is not a signed note",
            data(RevocationData {
                checkpoints: vec![note[..note.find("\n\n").unwrap() + 1].to_string()],
                evidence: vec![],
            }),
        ),
        (
            "checkpoints out of order",
            raw_data(vec![(
                "checkpoints",
                Value::Array(sorted_notes.iter().rev().map(|n| t(n)).collect()),
            )]),
        ),
        (
            "evidence out of order",
            raw_data(vec![
                ("checkpoints", Value::Array(vec![t(&note)])),
                (
                    "evidence",
                    Value::Array(vec![
                        evidence_value(&other_index),
                        evidence_value(&evidence),
                    ]),
                ),
            ]),
        ),
        (
            "the same evidence twice",
            raw_data(vec![
                ("checkpoints", Value::Array(vec![t(&note)])),
                (
                    "evidence",
                    Value::Array(vec![evidence_value(&evidence), evidence_value(&evidence)]),
                ),
            ]),
        ),
        (
            "an empty list of checkpoints",
            raw_data(vec![("checkpoints", Value::Array(vec![]))]),
        ),
        ("an undefined key", raw_data(vec![("epoch", u(1))])),
        ("data that is an array", cbor::encode(&Value::Array(vec![]))),
    ];
    let required = {
        let mut e = fetched.clone();
        e.require(revocation::NAMESPACE);
        e
    };

    let exchanges: Vec<(&str, &Envelope, Envelope, bool)> = vec![
        (
            "a checkpoint, for a latest",
            &latest,
            respond(latest.request_hash(), checkpoint.clone()),
            true,
        ),
        (
            "a failure, for an inclusion",
            &inclusion,
            respond(
                inclusion.request_hash(),
                Outcome::Failure(revocation::out_of_range()),
            ),
            true,
        ),
        (
            "an inclusion proof, for an inclusion",
            &inclusion,
            respond(inclusion.request_hash(), inclusion_result.clone()),
            true,
        ),
        (
            "entries, for a latest",
            &latest,
            respond(latest.request_hash(), entries_result.clone()),
            false,
        ),
        (
            "a consistency proof, for an inclusion",
            &inclusion,
            respond(inclusion.request_hash(), consistency_result.clone()),
            false,
        ),
        (
            "a checkpoint, for a solve",
            &solve,
            respond(solve.request_hash(), checkpoint.clone()),
            false,
        ),
        (
            "a construction, for a latest",
            &latest,
            respond(
                latest.request_hash(),
                Outcome::Object(Object::Construction(add_comm(lean_goal().content_hash()))),
            ),
            false,
        ),
    ];

    let mut out = Vec::new();
    for (name, envelope) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(decoded, envelope, "{name}");
        revocation::check(&decoded).expect(name);
        out.push(json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        }));
    }
    let invalid = invalid
        .into_iter()
        .map(|(name, value)| (name, cbor::encode(&value)))
        .chain(invalid_data.into_iter().map(|(name, data)| {
            (
                name,
                with_data_bytes(
                    respond(fetch.request_hash(), Outcome::Object(dependency.clone())),
                    data,
                )
                .encode(),
            )
        }))
        .chain([("revocation/v1 in required", required.encode())]);
    for (name, bytes) in invalid {
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(revocation::check(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "message", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    for (name, request, response, valid) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let got = revocation::accept(request, r);
        assert_eq!(got.is_ok(), valid, "{name}: {got:?}");
        let mut v = json!({
            "name": name,
            "kind": "exchange",
            "request": hex(&request.encode()),
            "hex": hex(&response.encode()),
            "valid": valid,
        });
        if !valid {
            v["error"] = json!("mismatch");
        }
        out.push(v);
    }
    out
}

fn with_data_bytes(mut envelope: Envelope, data: Vec<u8>) -> Envelope {
    envelope.ext.insert(revocation::NAMESPACE.into(), data);
    envelope
}

pub fn vectors() -> Json {
    let objects = objects();
    let (mut out, entries) = revocation_vectors(&objects);
    out.extend(log_vectors(&entries));
    out.extend(checkpoint_vectors(&entries));
    out.extend(taint_vectors(&objects));
    out.extend(message_vectors(&entries, &objects));
    json!({
        "description": "The revocation/v1 extension. A vector of kind `revocation` is a log entry: for a valid vector, it is a valid revocation (Section 3.3) of `revoked` by `issuer`, whose signed bytes are `signed_bytes`; for an invalid vector, a node MUST NOT treat it as a valid revocation. A vector of kind `log` lists the entries of a log, whether each is a valid revocation, the root hash of each size from 0 (Section 5.1), the inclusion proof of every entry in every size that includes it, and the consistency proof between every pair of sizes (Section 5.2). A vector of kind `inclusion` or `consistency` is a proof that MUST NOT verify. A vector of kind `checkpoint` is a signed note: for a valid vector, it is a valid checkpoint of the log with `origin` and Ed25519 key `key` (Section 5.3), of `size` and root hash `root`; for an invalid vector, it is not. A vector of kind `taint` lists objects and the revoked content hashes, and `tainted` lists the content hashes of the objects that are tainted, in the order of `objects` (Section 4). A vector of kind `message` is an envelope that is valid under the core: for a valid vector, it decodes, re-encodes to the same bytes, and has the request hash `request_hash`; for an invalid vector, a receiver that implements the extension MUST discard it, and `error` is `invalid`. A vector of kind `exchange` is a response, in `hex`, to the call in `request`: for a valid vector, the requester accepts it; for an invalid vector, the requester MUST discard it, and `error` is `mismatch`.",
        "keys": {
            "issuer": ISSUER,
            "operator": OPERATOR,
            "witness": WITNESS,
        },
        "vectors": out,
    })
}
