use super::exchange_log;
use super::{
    b, example_goal, hex, item, m, mh, named, nonce, respond, secret_json, secret_key, t, u, Json,
};
use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit, Nonce};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::exchange::{self, Discard, Dispute, Offer, OpenError, Sealed, ValidityProof};
use cronch_protocol::exchange::{Ruling, Verdict};
use cronch_protocol::{signed, Call, Construction, Envelope, Extension, Failure, Hash, Solve};
use cronch_protocol::{Key, Object, Outcome, Payload, Reason, Response, SecretKey, Signatures};
use serde_json::json;
use std::collections::BTreeMap;

/// RFC 8032's test keys 1, 2 and 3: <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>.
pub(super) const REQUESTER: &str =
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const SOLVER: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";
const ARBITER: &str = "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7";

const USD: &str = cronch_protocol::budget::MICRO_USD;
const TERM: &str = "fun a b => Nat.add_comm a b";
const KEY: [u8; 32] = [0x42; 32];

pub(super) fn secret(hex: &str) -> SecretKey {
    secret_key(Some(hex), None)
}

pub(super) fn key_of(hex: &str) -> Key {
    signed::public_key(&secret(hex))
}

/// The construction being sold: complete, with no links.
fn sold() -> Construction {
    Construction {
        term: super::form("text", vec![("text", t(TERM))]),
    }
}

fn price() -> BTreeMap<String, u64> {
    BTreeMap::from([(USD.to_string(), 2_500_000)])
}

fn offer(arbiter: Option<Key>) -> Envelope {
    Offer::new(price(), arbiter)
        .unwrap()
        .envelope(
            example_goal(),
            nonce(),
            &secret(REQUESTER),
            Some(key_of(SOLVER)),
        )
        .unwrap()
}

fn sealed_response(offer: &Envelope, sealed: &Sealed) -> Envelope {
    sealed
        .envelope(offer, (16u8..32).collect(), &secret(SOLVER))
        .unwrap()
}

/// Encrypts `plaintext` as a sealed construction that claims the content hash `claimed`,
/// whatever `plaintext` is.
fn seal_raw(key: &[u8; 32], claimed: Hash, plaintext: &[u8]) -> Sealed {
    let mut ciphertext = plaintext.to_vec();
    let tag = ChaCha20Poly1305::new(&(*key).into())
        .encrypt_inout_detached(
            &Nonce::from([0; 12]),
            &claimed.to_multihash(),
            ciphertext.as_mut_slice().into(),
        )
        .unwrap();
    ciphertext.extend_from_slice(&tag);
    Sealed::new(claimed, ciphertext, Hash::of(key), None, None).unwrap()
}

/// `sealed` with its ciphertext's first byte flipped.
fn tampered(sealed: &Sealed) -> Sealed {
    let mut ciphertext = sealed.ciphertext().to_vec();
    ciphertext[0] ^= 1;
    Sealed::new(
        *sealed.content_hash(),
        ciphertext,
        *sealed.lock(),
        None,
        None,
    )
    .unwrap()
}

fn sealed_fields(s: &Sealed) -> Vec<(&'static str, Value)> {
    vec![
        ("construction", mh(s.content_hash())),
        ("ciphertext", b(s.ciphertext())),
        ("lock", mh(s.lock())),
    ]
}

fn with(
    mut fields: Vec<(&'static str, Value)>,
    key: &'static str,
    value: Option<Value>,
) -> Vec<(&'static str, Value)> {
    fields.retain(|(k, _)| *k != key);
    fields.extend(value.map(|v| (key, v)));
    fields
}

pub(super) fn extension(kind: &str, fields: Vec<(&str, Value)>) -> Extension {
    let fields = fields
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    Extension::new(kind, fields).unwrap()
}

/// A response to `offer` whose result is the `exchange/v1` result `kind` with `fields`, signed
/// by the solver, requiring the signature if `required`.
fn signed_result(
    offer: &Envelope,
    kind: &str,
    fields: Vec<(&str, Value)>,
    required: bool,
) -> Envelope {
    let response = Response::new(
        offer.request_hash(),
        Outcome::Extension(extension(kind, fields)),
    );
    let mut envelope = Envelope::new((16u8..32).collect(), Payload::Response(response));
    signed::sign(
        &mut envelope,
        &secret(SOLVER),
        Some(key_of(REQUESTER)),
        required,
    )
    .unwrap();
    envelope
}

/// A solve carrying `data` under `exchange/v1`, whose `exchange/v1` requirement and signature are
/// as given.
pub(super) fn offer_with(
    data: Vec<u8>,
    payload: Payload,
    require: bool,
    sign: Option<bool>,
) -> Envelope {
    let mut envelope = Envelope::new(nonce(), payload);
    envelope.insert_extension(exchange::NAMESPACE.into(), data, require);
    if let Some(required) = sign {
        signed::sign(
            &mut envelope,
            &secret(REQUESTER),
            Some(key_of(SOLVER)),
            required,
        )
        .unwrap();
    }
    envelope
}

pub(super) fn solve() -> Payload {
    Payload::Call(Call::Solve(Solve::new(example_goal())))
}

fn offer_value(price: Value) -> Vec<u8> {
    cbor::encode(&m(vec![("price", price)]))
}

fn dispute_envelope(
    offer: &Envelope,
    response: &Envelope,
    key: [u8; 32],
    signer: &str,
) -> Envelope {
    Dispute {
        offer: offer.encode(),
        response: response.encode(),
        key,
    }
    .envelope(vec![0x33; 16], &secret(signer), key_of(ARBITER))
    .unwrap()
}

fn signed_call(call: Call, required: bool) -> Envelope {
    let mut envelope = Envelope::new(vec![0x33; 16], Payload::Call(call));
    signed::sign(
        &mut envelope,
        &secret(REQUESTER),
        Some(key_of(ARBITER)),
        required,
    )
    .unwrap();
    envelope
}

fn ruling_fields(r: &Ruling) -> Vec<(&'static str, Value)> {
    vec![
        ("request", mh(&r.request)),
        ("construction", mh(&r.construction)),
        ("verdict", t(r.verdict.as_str())),
        ("arbiter", item(&r.arbiter.encode())),
        ("signature", item(&r.signature.encode())),
    ]
}

fn open_error(e: OpenError) -> &'static str {
    match e {
        OpenError::Lock => "lock",
        OpenError::Tag => "tag",
        OpenError::Construction => "construction",
    }
}

fn discard_kind(d: &Discard) -> &'static str {
    match d {
        Discard::OtherExchange => "exchange",
        Discard::BadSignature => "signature",
        Discard::Mismatch(_) | Discard::Invalid(_) => "mismatch",
    }
}

pub fn vectors() -> Json {
    let arbiter = key_of(ARBITER);
    let call = offer(Some(arbiter));
    let bare = offer(None);
    let sealed = exchange::seal(&KEY, &sold()).unwrap();
    let response = sealed_response(&call, &sealed);
    let proven = {
        let s = exchange::seal(&KEY, &sold()).unwrap();
        Sealed::new(
            *s.content_hash(),
            s.ciphertext().to_vec(),
            *s.lock(),
            Some("https://payments.example/incoming/1".into()),
            Some(ValidityProof {
                system: "example-zkvm@1".into(),
                proof: b"a proof in the example system".to_vec(),
            }),
        )
        .unwrap()
    };
    let dispute = dispute_envelope(&call, &response, KEY, REQUESTER);
    let ruling = exchange::sign_ruling(
        &secret(ARBITER),
        call.request_hash(),
        *sealed.content_hash(),
        Verdict::Valid,
    )
    .unwrap();
    let evidence = Failure {
        reason: Reason::Extension(exchange::EVIDENCE.into()),
        detail: Some(b"the key is not the sealed construction's".to_vec()),
    };

    let posted = exchange_log::messages();
    let mut valid: Vec<(&str, Envelope, Option<Key>)> = vec![
        (
            "an offer with an arbiter",
            call.clone(),
            Some(key_of(SOLVER)),
        ),
        (
            "an offer without an arbiter",
            bare.clone(),
            Some(key_of(SOLVER)),
        ),
        (
            "an offer in two currencies",
            Offer::new(
                BTreeMap::from([
                    (USD.to_string(), 2_500_000),
                    ("budget/v1:iso4217_eur_e2".to_string(), 230),
                ]),
                Some(arbiter),
            )
            .unwrap()
            .envelope(
                example_goal(),
                nonce(),
                &secret(REQUESTER),
                Some(key_of(SOLVER)),
            )
            .unwrap(),
            Some(key_of(SOLVER)),
        ),
        (
            "a sealed construction",
            response.clone(),
            Some(key_of(REQUESTER)),
        ),
        (
            "a sealed construction with a payment URI and a validity proof",
            sealed_response(&call, &proven),
            Some(key_of(REQUESTER)),
        ),
        ("a dispute", dispute.clone(), Some(arbiter)),
        (
            "a ruling",
            respond(dispute.request_hash(), ruling.to_outcome()),
            None,
        ),
        (
            "an evidence failure",
            respond(dispute.request_hash(), Outcome::Failure(evidence)),
            None,
        ),
    ];

    valid.extend(posted.valid);

    let mut invalid: Vec<(&str, Envelope)> = vec![
        (
            "an offer that doesn't require exchange/v1",
            offer_with(
                offer_value(m(vec![(USD, u(1))])),
                solve(),
                false,
                Some(true),
            ),
        ),
        (
            "an offer whose signature is not required",
            offer_with(
                offer_value(m(vec![(USD, u(1))])),
                solve(),
                true,
                Some(false),
            ),
        ),
        (
            "an unsigned offer",
            offer_with(offer_value(m(vec![(USD, u(1))])), solve(), true, None),
        ),
        (
            "exchange/v1 data on a fetch",
            offer_with(
                offer_value(m(vec![(USD, u(1))])),
                Payload::Call(Call::Fetch(named("a goal"))),
                true,
                Some(true),
            ),
        ),
        (
            "an offer with an empty price",
            offer_with(offer_value(m(vec![])), solve(), true, Some(true)),
        ),
        (
            "a price in a unit that isn't an extension name",
            offer_with(
                offer_value(m(vec![("USD", u(1))])),
                solve(),
                true,
                Some(true),
            ),
        ),
        (
            "a price whose amount is text",
            offer_with(
                offer_value(m(vec![(USD, t("2.50"))])),
                solve(),
                true,
                Some(true),
            ),
        ),
        (
            "an offer whose arbiter is 31 bytes",
            offer_with(
                cbor::encode(&m(vec![
                    ("price", m(vec![(USD, u(1))])),
                    ("arbiter", b(&[1; 31])),
                ])),
                solve(),
                true,
                Some(true),
            ),
        ),
        (
            "an offer with an undefined key",
            offer_with(
                cbor::encode(&m(vec![
                    ("price", m(vec![(USD, u(1))])),
                    ("currency", t("USD")),
                ])),
                solve(),
                true,
                Some(true),
            ),
        ),
        (
            "a sealed construction whose construction is a link, not a hash",
            signed_result(
                &call,
                exchange::SEALED,
                with(
                    sealed_fields(&sealed),
                    "construction",
                    Some(sealed.content_hash().to_link()),
                ),
                true,
            ),
        ),
        (
            "a sealed construction with a header, which its content hash replaces",
            signed_result(
                &call,
                exchange::SEALED,
                with(
                    sealed_fields(&sealed),
                    "header",
                    Some(m(vec![("type", t("construction"))])),
                ),
                true,
            ),
        ),
        (
            "a sealed construction whose ciphertext is 15 bytes",
            signed_result(
                &call,
                exchange::SEALED,
                with(sealed_fields(&sealed), "ciphertext", Some(b(&[7; 15]))),
                true,
            ),
        ),
        (
            "a sealed construction whose lock is a digest, not a hash",
            signed_result(
                &call,
                exchange::SEALED,
                with(
                    sealed_fields(&sealed),
                    "lock",
                    Some(b(sealed.lock().digest())),
                ),
                true,
            ),
        ),
        (
            "a sealed construction with an empty payment URI",
            signed_result(
                &call,
                exchange::SEALED,
                with(sealed_fields(&sealed), "pay_to", Some(t(""))),
                true,
            ),
        ),
        (
            "a validity proof with an empty system",
            signed_result(
                &call,
                exchange::SEALED,
                with(
                    sealed_fields(&sealed),
                    "proof",
                    Some(m(vec![("system", t("")), ("proof", b(b"p"))])),
                ),
                true,
            ),
        ),
        (
            "a sealed construction whose signature is not required",
            signed_result(&call, exchange::SEALED, sealed_fields(&sealed), false),
        ),
        (
            "an unsigned sealed construction",
            respond(
                call.request_hash(),
                Outcome::Extension(extension(exchange::SEALED, sealed_fields(&sealed))),
            ),
        ),
        (
            "a dispute whose key is 31 bytes",
            signed_call(
                Call::Extension(extension(
                    exchange::DISPUTE,
                    vec![
                        ("offer", b(&call.encode())),
                        ("response", b(&response.encode())),
                        ("key", b(&[0x42; 31])),
                    ],
                )),
                true,
            ),
        ),
        (
            "a dispute whose signature is not required",
            signed_call(
                Dispute {
                    offer: call.encode(),
                    response: response.encode(),
                    key: KEY,
                }
                .to_call(),
                false,
            ),
        ),
        (
            "a ruling whose verdict is neither valid nor invalid",
            respond(
                dispute.request_hash(),
                Outcome::Extension(extension(
                    exchange::RULING,
                    with(ruling_fields(&ruling), "verdict", Some(t("unclear"))),
                )),
            ),
        ),
        (
            "a ruling whose signature is 63 bytes",
            respond(
                dispute.request_hash(),
                Outcome::Extension(extension(
                    exchange::RULING,
                    with(
                        ruling_fields(&ruling),
                        "signature",
                        Some(m(vec![("Ed25519", b(&[1; 63]))])),
                    ),
                )),
            ),
        ),
        (
            "an exchange/v1 call that this document does not define",
            signed_call(
                Call::Extension(extension("exchange/v1:settle", vec![("key", b(&KEY))])),
                true,
            ),
        ),
        (
            "an exchange/v1 result that this document does not define",
            respond(
                call.request_hash(),
                Outcome::Extension(extension("exchange/v1:paid", vec![])),
            ),
        ),
    ];

    invalid.extend(posted.invalid);

    let garbage = tampered(&sealed);
    let plaintext = Object::Construction(sold()).encode();
    let mismatched = seal_raw(&KEY, Hash::of(b"some other construction"), &plaintext);
    let linked = {
        let plaintext = Object::Construction(super::partial()).encode();
        seal_raw(&KEY, Hash::of(&plaintext), &plaintext)
    };
    let not_construction = {
        let plaintext = Object::Goal(example_goal()).encode();
        seal_raw(&KEY, Hash::of(&plaintext), &plaintext)
    };
    let openings: Vec<(&str, &Sealed, [u8; 32], Option<&str>)> = vec![
        ("the sealed construction's own key", &sealed, KEY, None),
        ("a sealed construction with a proof", &proven, KEY, None),
        ("another key", &sealed, [0x43; 32], Some("lock")),
        (
            "a ciphertext altered after sealing",
            &garbage,
            KEY,
            Some("tag"),
        ),
        (
            "a plaintext whose digest isn't the sealed content hash",
            &mismatched,
            KEY,
            Some("construction"),
        ),
        (
            "a construction with a link",
            &linked,
            KEY,
            Some("construction"),
        ),
        (
            "a plaintext that is a goal, not a construction",
            &not_construction,
            KEY,
            Some("construction"),
        ),
    ];

    let plain_solve = Envelope::new(nonce(), solve());
    let unsolicited = sealed_response(&plain_solve, &sealed);
    let altered = {
        let mut e = response.clone();
        let Payload::Response(r) = &mut e.payload else {
            unreachable!()
        };
        r.result = tampered(&sealed).to_outcome();
        e
    };
    let construction = Object::Construction(sold());
    let ruling_reply = |r: &Ruling| respond(dispute.request_hash(), r.to_outcome());
    let mut exchanges: Vec<(&str, &Envelope, Envelope, Option<&str>)> = vec![
        ("a sealed construction", &call, response.clone(), None),
        (
            "an unsealed construction",
            &call,
            respond(call.request_hash(), Outcome::Object(construction)),
            None,
        ),
        (
            "a sealed construction for a solve that isn't an offer",
            &plain_solve,
            unsolicited,
            Some("mismatch"),
        ),
        (
            "a sealed construction altered after signing",
            &call,
            altered,
            Some("signature"),
        ),
        (
            "a ruling for an offer",
            &call,
            respond(call.request_hash(), ruling.to_outcome()),
            Some("mismatch"),
        ),
        ("a ruling", &dispute, ruling_reply(&ruling), None),
        (
            "a ruling about another offer",
            &dispute,
            ruling_reply(
                &exchange::sign_ruling(
                    &secret(ARBITER),
                    bare.request_hash(),
                    *sealed.content_hash(),
                    Verdict::Valid,
                )
                .unwrap(),
            ),
            Some("exchange"),
        ),
        (
            "a ruling about another construction",
            &dispute,
            ruling_reply(
                &exchange::sign_ruling(
                    &secret(ARBITER),
                    call.request_hash(),
                    named("another construction"),
                    Verdict::Invalid,
                )
                .unwrap(),
            ),
            Some("exchange"),
        ),
        (
            "a ruling by a party other than the offer's arbiter",
            &dispute,
            ruling_reply(
                &exchange::sign_ruling(
                    &secret(SOLVER),
                    call.request_hash(),
                    *sealed.content_hash(),
                    Verdict::Valid,
                )
                .unwrap(),
            ),
            Some("exchange"),
        ),
        (
            "a ruling whose verdict was altered after signing",
            &dispute,
            ruling_reply(&Ruling {
                verdict: Verdict::Invalid,
                ..ruling.clone()
            }),
            Some("signature"),
        ),
    ];

    exchanges.push((
        "an entry for an offer of a sale",
        &call,
        exchange_log::entry_response(&call),
        Some("mismatch"),
    ));
    exchanges.extend(
        posted
            .exchanges
            .iter()
            .map(|(name, request, response, error)| (*name, request, response.clone(), *error)),
    );

    let garbage_response = sealed_response(&call, &garbage);
    let mismatched_response = sealed_response(&call, &mismatched);
    let forged_offer = {
        let mut e = call.clone();
        let data = signed::Signed::of(&e).unwrap().unwrap();
        let mut ed25519 = *data.signature().ed25519().unwrap();
        ed25519[63] ^= 1;
        let signature = Signatures::new(Some(ed25519), None).unwrap();
        let data = signed::Signed::new(*data.key(), data.audience().copied(), signature).unwrap();
        e.replace_data(signed::NAMESPACE.into(), data.encode());
        e.encode()
    };
    let other_arbiter = offer(Some(key_of(SOLVER)));
    let disputes: Vec<(&str, Envelope, Option<Option<&str>>)> = vec![
        ("an honest exchange", dispute.clone(), Some(None)),
        (
            "a ciphertext that doesn't decrypt under the key",
            dispute_envelope(&call, &garbage_response, KEY, REQUESTER),
            Some(Some("tag")),
        ),
        (
            "a plaintext whose digest isn't the sealed content hash",
            dispute_envelope(&call, &mismatched_response, KEY, REQUESTER),
            Some(Some("construction")),
        ),
        (
            "a key that isn't the sealed construction's",
            dispute_envelope(&call, &response, [0x43; 32], REQUESTER),
            None,
        ),
        (
            "an offer without an arbiter",
            dispute_envelope(&bare, &sealed_response(&bare, &sealed), KEY, REQUESTER),
            None,
        ),
        (
            "an offer naming another arbiter",
            dispute_envelope(
                &other_arbiter,
                &sealed_response(&other_arbiter, &sealed),
                KEY,
                REQUESTER,
            ),
            None,
        ),
        (
            "a dispute signed by a party other than the requester",
            dispute_envelope(&call, &response, KEY, SOLVER),
            None,
        ),
        (
            "a response to another offer",
            dispute_envelope(&call, &sealed_response(&bare, &sealed), KEY, REQUESTER),
            None,
        ),
        (
            "an offer whose signature doesn't verify",
            Dispute {
                offer: forged_offer,
                response: response.encode(),
                key: KEY,
            }
            .envelope(vec![0x33; 16], &secret(REQUESTER), arbiter)
            .unwrap(),
            None,
        ),
    ];

    let mut out = Vec::new();
    for (name, envelope, receiver) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(decoded, envelope, "{name}");
        exchange::check(&decoded).unwrap();
        let mut v = json!({
            "name": name,
            "kind": "message",
            "hex": hex(&bytes),
            "valid": true,
            "request_hash": envelope.request_hash().to_string(),
        });
        if let Some(receiver) = receiver {
            assert!(
                signed::verify(&decoded, &[receiver]).unwrap().is_some(),
                "{name}"
            );
            v["receiver"] = json!(receiver.to_string());
        }
        if let Payload::Response(r) = &decoded.payload {
            if let Some(ruling) = Ruling::of(&r.result).unwrap() {
                assert!(exchange::verify_ruling(&ruling), "{name}");
                v["ruling_signed_bytes"] = json!(hex(&ruling.signed_bytes()));
                v["secret_key"] = secret_json(&secret(ARBITER));
            }
        }
        if let Payload::Call(c) = &decoded.payload {
            if let Some(head) = exchange::Head::of(c).unwrap() {
                v["head_signed_bytes"] = json!(hex(&head.signed_bytes()));
                v["secret_key"] = secret_json(&secret(exchange_log::WITNESS));
            }
            if let Some(reveal) = exchange::Reveal::of(c).unwrap() {
                v["digest"] = json!(reveal.digest().unwrap().to_string());
            }
        }
        out.push(v);
    }
    for (name, envelope) in invalid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(exchange::check(&decoded).is_err(), "accepted: {name}");
        out.push(json!({
            "name": name, "kind": "message", "hex": hex(&bytes), "valid": false, "error": "invalid",
        }));
    }
    for a in &posted.acceptances {
        let offer = Offer::of(&a.offer).unwrap().unwrap();
        let posting = offer.posting().unwrap();
        let got = posting.accepts(&a.goal, &a.construction, &a.receipts, &a.holder);
        assert_eq!(got, a.accepted, "{}", a.name);
        let receipts: Vec<String> = a.receipts.iter().map(|r| hex(&r.encode())).collect();
        out.push(json!({
            "name": a.name,
            "kind": "acceptance",
            "hex": hex(&a.offer.encode()),
            "valid": true,
            "goal": hex(&Object::Goal(a.goal.clone()).encode()),
            "construction": a.construction.to_string(),
            "receipts": receipts,
            "holder": a.holder.iter().map(Key::to_string).collect::<Vec<_>>(),
            "accepted": a.accepted,
        }));
    }
    for (name, s, key, error) in openings {
        let response = sealed_response(&call, s);
        let got = exchange::open(s, &key);
        assert_eq!(got.as_ref().err().map(|e| open_error(*e)), error, "{name}");
        let mut v = json!({
            "name": name,
            "kind": "open",
            "hex": hex(&response.encode()),
            "key": hex(&key),
            "valid": error.is_none(),
        });
        match got {
            Ok(c) => {
                assert_eq!(
                    Object::Construction(c.clone()).content_hash(),
                    *s.content_hash()
                );
                v["construction"] = json!(s.content_hash().to_string());
            }
            Err(e) => v["error"] = json!(open_error(e)),
        }
        out.push(v);
    }
    for (name, request, response, error) in exchanges {
        let Payload::Response(r) = &response.payload else {
            unreachable!()
        };
        let is_dispute = matches!(&request.payload, Payload::Call(Call::Extension(_)));
        let host = key_of(exchange_log::HOST);
        let is_read = matches!(&request.payload, Payload::Call(c)
            if exchange::Read::of(c).is_ok_and(|r| r.is_some()));
        let got = if exchange::Entry::of(&r.result).is_ok_and(|e| e.is_some()) {
            exchange::accept_entry(request, &response).map(|_| ())
        } else if exchange::Entries::of(&r.result).is_ok_and(|e| e.is_some()) {
            exchange::accept_entries(request, &response, &host).map(|_| ())
        } else if is_dispute {
            exchange::accept_ruling(request, r).map(|_| ())
        } else {
            exchange::accept_sealed(request, &response).map(|_| ())
        };
        let kind = got.as_ref().err().map(discard_kind);
        assert_eq!(kind, error, "{name}: {got:?}");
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
        if is_read || exchange::Entries::of(&r.result).is_ok_and(|e| e.is_some()) {
            v["host"] = json!(host.to_string());
        }
        out.push(v);
    }
    for (name, envelope, expected) in disputes {
        assert!(
            signed::verify(&envelope, &[arbiter]).unwrap().is_some(),
            "{name}"
        );
        let got = exchange::arbitrate(&envelope, &arbiter);
        let mut v = json!({
            "name": name,
            "kind": "dispute",
            "hex": hex(&envelope.encode()),
            "receiver": arbiter.to_string(),
            "valid": expected.is_some(),
        });
        match (expected, got) {
            (Some(opening), Some(evidence)) => {
                assert_eq!(
                    evidence.opened.as_ref().err().map(|e| open_error(*e)),
                    opening,
                    "{name}"
                );
                v["request"] = json!(evidence.request.to_string());
                v["construction"] = json!(evidence.construction.to_string());
                match evidence.opened {
                    Ok(c) => assert_eq!(
                        &Object::Construction(c).content_hash(),
                        &evidence.construction
                    ),
                    Err(e) => v["opening"] = json!(open_error(e)),
                }
            }
            (None, None) => v["error"] = json!("evidence"),
            (expected, got) => panic!("{name}: expected {expected:?}, got {got:?}"),
        }
        out.push(v);
    }
    json!({
        "description": "The exchange/v1 extension. Every vector is a valid envelope under the core, and every key is a private key of RFC 8032, Section 7.1: the requester's is test 1, the solver's test 2, and the arbiter's test 3. The host of a log's is test 1024, and its witness's test SHA(abc). A vector of kind `message` is an offer, a dispute, a commit, a reveal, a head, a read, or a response to one: for a valid vector, it decodes, re-encodes to the same bytes, and has the request hash `request_hash`; its signed/v1 signature verifies for the receiver whose key is `receiver`, if given; a ruling's signed bytes are `ruling_signed_bytes`, its signature verifies under its `arbiter`, and signing those bytes with `secret_key` produces it; a head's signed bytes are `head_signed_bytes`, and signing those bytes with `secret_key` produces its signature under its `witness`; and the digest of a reveal is `digest`. For an invalid vector of kind `message`, a receiver that implements the extension MUST discard the message, and `error` is `invalid`. A vector of kind `acceptance` is an offer of a bounty, an answer's `goal` (the encoding of the goal) and `construction` (the text representation of the construction's content hash), `receipts`, the encodings of the check receipts that a party holds, each a check receipt or a check run (read as the check receipt it stands for), and `holder`, the keys of the offer's holder: the answer is accepted if and only if `accepted` is true. A vector of kind `open` is a response whose result is a sealed construction, and a candidate key, `key`: for a valid vector, opening it with the key yields the construction whose content hash is `construction`; for an invalid vector, the opening fails, and `error` is `lock` if the key's digest is not the lock, `tag` if the tag does not verify, and `construction` if the plaintext's digest is not the sealed content hash, or the plaintext is not the encoding of a construction without links. A vector of kind `exchange` is a response, in `hex`, to the offer, dispute, commit, reveal, head or read in `request`, and for a read or entries, `host`, the key of the log's host: for a valid vector, the requester accepts it; for an invalid vector, it MUST discard it, and `error` is `mismatch` if the core or this extension does not permit the result for the call, an entry's body is not the call's envelope, or entries name another log or position than the read's, or begin another log, `exchange` if a ruling is about another offer or construction or is by another arbiter, and `signature` if a signature does not verify, or entries are not signed by `host`. A vector of kind `dispute` is a dispute received by the arbiter whose key is `receiver`: for a valid vector, the evidence establishes the exchange whose offer has the request hash `request` and whose sealed content hash is `construction`, and opening it with the dispute's key yields that construction, or fails as `opening` states; for an invalid vector, the arbiter responds with the reason `exchange/v1:evidence`, and `error` is `evidence`.",
        "vectors": out,
    })
}
