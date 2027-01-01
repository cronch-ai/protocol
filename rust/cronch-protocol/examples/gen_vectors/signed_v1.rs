//! The `signed/v1` vectors.

use super::{b, carrying, complete, example_goal, hex, item, m, nonce, respond, secret_json};
use super::{checker, example_check_receipt, secret_key, t, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::signed::{ED25519, ML_DSA_65};
use cronch_protocol::{
    role, Call, CheckReceipt, CheckResult, CheckRun, Envelope, Hash, Object, Outcome, Payload,
    Solve, Tool,
};
use cronch_protocol::{signed, Deadline, Key, SecretKey, Signatures, Signed};
use curve25519_dalek::constants::{ED25519_BASEPOINT_POINT, EIGHT_TORSION};
use curve25519_dalek::{EdwardsPoint, Scalar};
use serde_json::json;
use sha2::{Digest, Sha512};

/// The private keys of <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>, tests 1 and 2.
const ED25519_1: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const ED25519_2: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";

/// The ML-DSA-65 seeds of NIST's ACVP keyGen test group 2, tests 26 and 27:
/// <https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files/ML-DSA-keyGen-FIPS204>.
const ML_DSA_1: &str = "89fa68c4fb91ef4b99881feec9c101b9b58387d20ac49067fcd0948ee63abdf7";
const ML_DSA_2: &str = "27ccee12fe2bd8bb77367ecd5c81f479c095a190508fb17df51d0b1cb5454772";

/// The offset of the hint in an ML-DSA-65 signature, and the hint's bound ω, from FIPS 204,
/// Table 1 and Algorithm 26: c̃ is 48 bytes, z is 5 polynomials of 640 bytes, and the hint is
/// ω + k = 55 + 6 bytes.
const HINT: usize = 48 + 5 * 640;
const OMEGA: u8 = 55;

fn hybrid_1() -> SecretKey {
    secret_key(Some(ED25519_1), Some(ML_DSA_1))
}

fn hybrid_2() -> SecretKey {
    secret_key(Some(ED25519_2), Some(ML_DSA_2))
}

pub fn ed25519_1() -> SecretKey {
    secret_key(Some(ED25519_1), None)
}

fn ml_dsa_1() -> SecretKey {
    secret_key(None, Some(ML_DSA_1))
}

fn seed(hex: &str) -> [u8; 32] {
    super::unhex(hex).try_into().unwrap()
}

/// `envelope` with `signed/v1` data of `key` and `signature`.
fn with_signature(mut envelope: Envelope, key: Key, signature: Signatures) -> Envelope {
    let data = Signed::new(key, None, signature).unwrap().encode();
    envelope.ext.insert(signed::NAMESPACE.to_string(), data);
    envelope
}

fn ed25519_key(key: [u8; 32]) -> Key {
    Key::new(Some(key), None).unwrap()
}

fn ed25519_signature(signature: [u8; 64]) -> Signatures {
    Signatures::new(Some(signature), None).unwrap()
}

/// Signs `envelope` with the Ed25519 key `[a]B + a_torsion` and R = `[r]B + r_torsion`.
fn sign_by_hand(
    envelope: Envelope,
    a: Scalar,
    a_torsion: EdwardsPoint,
    r: Scalar,
    r_torsion: EdwardsPoint,
) -> Envelope {
    let key = (a * ED25519_BASEPOINT_POINT + a_torsion)
        .compress()
        .to_bytes();
    let big_r = (r * ED25519_BASEPOINT_POINT + r_torsion)
        .compress()
        .to_bytes();
    let digest: [u8; 64] = Sha512::new()
        .chain_update(big_r)
        .chain_update(key)
        .chain_update(signed::signed_bytes(&envelope, &ed25519_key(key), None))
        .finalize()
        .into();
    let k = Scalar::from_bytes_mod_order_wide(&digest);
    let s = r + k * a;
    let mut signature = [0u8; 64];
    signature[..32].copy_from_slice(&big_r);
    signature[32..].copy_from_slice(s.as_bytes());
    with_signature(envelope, ed25519_key(key), ed25519_signature(signature))
}

/// `n + L` as 32 little-endian bytes, for `n` < L.
fn plus_order(n: &[u8]) -> [u8; 32] {
    const L: [u8; 32] = [
        0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde,
        0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
    ];
    let mut out = [0u8; 32];
    let mut carry = 0u16;
    for i in 0..32 {
        let sum = u16::from(n[i]) + u16::from(L[i]) + carry;
        out[i] = sum as u8;
        carry = sum >> 8;
    }
    assert_eq!(carry, 0);
    out
}

/// `envelope` with its `signed/v1` data replaced by `data`.
fn replaced(mut envelope: Envelope, data: Signed) -> Envelope {
    envelope.replace_data(signed::NAMESPACE.to_string(), data.encode());
    envelope
}

pub fn vectors() -> Json {
    let goal = example_goal();
    let call = || {
        Envelope::new(
            nonce(),
            Payload::Call(Call::Solve(Solve::new(goal.clone()))),
        )
    };
    let sign = |mut envelope: Envelope, secret: &SecretKey, audience, required| {
        signed::sign(&mut envelope, secret, audience, required).unwrap();
        envelope
    };

    let key_1 = signed::public_key(&hybrid_1());
    let key_2 = signed::public_key(&hybrid_2());

    let plain = sign(call(), &hybrid_1(), None, false);
    let addressed = {
        let mut envelope = call();
        envelope.nonce[15] ^= 0xff;
        sign(envelope, &hybrid_1(), Some(key_2), true)
    };
    let required = {
        let mut envelope = call();
        Deadline::from_millis(60_000)
            .unwrap()
            .attach(&mut envelope, true);
        sign(envelope, &hybrid_1(), None, true)
    };
    let response = sign(
        respond(
            required.request_hash(),
            Outcome::Object(Object::Construction(complete())),
        ),
        &hybrid_2(),
        Some(key_1),
        false,
    );
    let ed25519_only = sign(call(), &ed25519_1(), None, false);
    let ml_dsa_only = sign(call(), &ml_dsa_1(), None, false);

    let valid = vec![
        ("a signed call", hybrid_1(), None, plain.clone()),
        (
            "a signed call, required, with a required deadline",
            hybrid_1(),
            None,
            required,
        ),
        (
            "a signed call for an audience, required",
            hybrid_1(),
            Some(key_2),
            addressed.clone(),
        ),
        (
            "a signed response to the required signed call, for its signer",
            hybrid_2(),
            Some(key_1),
            response,
        ),
        (
            "a call signed by an Ed25519 key alone",
            ed25519_1(),
            None,
            ed25519_only.clone(),
        ),
        (
            "a call signed by an ML-DSA-65 key alone",
            ml_dsa_1(),
            None,
            ml_dsa_only,
        ),
    ];

    let data = Signed::of(&plain).unwrap().unwrap();
    let ed_key = *data.key().ed25519().unwrap();
    let ml_key = *data.key().ml_dsa_65().unwrap();
    let ed_sig = *data.signature().ed25519().unwrap();
    let ml_sig = *data.signature().ml_dsa_65().unwrap();
    let key = || item(&data.key().encode());
    let signature = || item(&data.signature().encode());
    let ed25519_alone = m(vec![(ED25519, b(&ed_key))]);
    let malformed: Vec<(&str, Value)> = vec![
        ("data that is not a map", b(&ed_key)),
        ("without signature", m(vec![("key", key())])),
        ("without key", m(vec![("signature", signature())])),
        (
            "an Ed25519 public key of 31 bytes",
            m(vec![
                (
                    "key",
                    m(vec![(ED25519, b(&ed_key[..31])), (ML_DSA_65, b(&ml_key))]),
                ),
                ("signature", signature()),
            ]),
        ),
        (
            "an ML-DSA-65 public key of 1951 bytes",
            m(vec![
                (
                    "key",
                    m(vec![(ED25519, b(&ed_key)), (ML_DSA_65, b(&ml_key[..1951]))]),
                ),
                ("signature", signature()),
            ]),
        ),
        (
            "an Ed25519 signature of 63 bytes",
            m(vec![
                ("key", key()),
                (
                    "signature",
                    m(vec![(ED25519, b(&ed_sig[..63])), (ML_DSA_65, b(&ml_sig))]),
                ),
            ]),
        ),
        (
            "an ML-DSA-65 signature of 3308 bytes",
            m(vec![
                ("key", key()),
                (
                    "signature",
                    m(vec![(ED25519, b(&ed_sig)), (ML_DSA_65, b(&ml_sig[..3308]))]),
                ),
            ]),
        ),
        (
            "a key that is a bare Ed25519 public key",
            m(vec![("key", b(&ed_key)), ("signature", b(&ed_sig))]),
        ),
        (
            "an empty key",
            m(vec![("key", m(vec![])), ("signature", m(vec![]))]),
        ),
        (
            "a key of an algorithm this version does not define",
            m(vec![
                (
                    "key",
                    m(vec![(ED25519, b(&ed_key)), ("ML-DSA-44", b(&[0; 1312]))]),
                ),
                (
                    "signature",
                    m(vec![(ED25519, b(&ed_sig)), ("ML-DSA-44", b(&[0; 2420]))]),
                ),
            ]),
        ),
        (
            "the key as text",
            m(vec![
                ("key", t(&data.key().to_string())),
                ("signature", signature()),
            ]),
        ),
        (
            "an audience of a 31-byte Ed25519 public key",
            m(vec![
                ("key", key()),
                ("audience", m(vec![(ED25519, b(&ed_key[..31]))])),
                ("signature", signature()),
            ]),
        ),
        (
            "a key of both algorithms with only an Ed25519 signature",
            m(vec![
                ("key", key()),
                ("signature", m(vec![(ED25519, b(&ed_sig))])),
            ]),
        ),
        (
            "an Ed25519 key with an ML-DSA-65 signature as well",
            m(vec![("key", ed25519_alone), ("signature", signature())]),
        ),
        (
            "an undefined key",
            m(vec![
                ("key", key()),
                ("signature", signature()),
                ("alg", t("ML-DSA-65")),
            ]),
        ),
    ];

    let readdressed = {
        let data = Signed::of(&addressed).unwrap().unwrap();
        replaced(
            addressed.clone(),
            Signed::new(*data.key(), Some(key_1), *data.signature()).unwrap(),
        )
    };
    let unaddressed = {
        let data = Signed::of(&addressed).unwrap().unwrap();
        replaced(
            addressed.clone(),
            Signed::new(*data.key(), None, *data.signature()).unwrap(),
        )
    };
    let mut tampered = plain.clone();
    tampered.nonce[0] ^= 1;
    let mut made_required = plain.clone();
    let required_data = made_required.remove_extension(signed::NAMESPACE).unwrap();
    made_required.insert_extension(signed::NAMESPACE.to_string(), required_data, true);
    let with_signatures = |ed25519: [u8; 64], ml_dsa_65: [u8; 3309]| {
        replaced(
            plain.clone(),
            Signed::new(
                *data.key(),
                None,
                Signatures::new(Some(ed25519), Some(ml_dsa_65)).unwrap(),
            )
            .unwrap(),
        )
    };
    let mut ed_flipped = ed_sig;
    ed_flipped[0] ^= 1;
    let mut ml_flipped = ml_sig;
    ml_flipped[0] ^= 1;
    // The last byte of the hint counts the hints of all k polynomials, which is at most ω.
    let mut bad_hint = ml_sig;
    bad_hint[HINT + usize::from(OMEGA) + 5] = OMEGA + 1;
    let stripped = replaced(
        plain.clone(),
        Signed::new(ed25519_key(ed_key), None, ed25519_signature(ed_sig)).unwrap(),
    );

    let ed_data = Signed::of(&ed25519_only).unwrap().unwrap();
    let ed_only_sig = *ed_data.signature().ed25519().unwrap();
    let mut high_s = ed_only_sig;
    high_s[32..].copy_from_slice(&plus_order(&ed_only_sig[32..]));
    let neutral = {
        let mut point = [0u8; 32];
        point[0] = 1;
        point
    };
    let a = Scalar::from_bytes_mod_order(seed(ED25519_1));
    let r = Scalar::from_bytes_mod_order(seed(ED25519_2));
    let zero = EdwardsPoint::default();
    let torsion = EIGHT_TORSION[1];
    // The cofactorless equation holds here only if 8 divides k.
    let mixed_key = (0u8..)
        .map(|i| {
            let mut envelope = call();
            envelope.nonce[15] = i;
            sign_by_hand(envelope, a, torsion, r, zero)
        })
        .find(|e| signed::verify(e, &[]).is_err())
        .unwrap();
    let bad_signatures = vec![
        ("the envelope changed after signing", tampered),
        ("signed/v1 made required after signing", made_required),
        ("the audience changed after signing", readdressed),
        ("the audience removed after signing", unaddressed),
        (
            "the signatures of another key",
            with_signature(plain.clone(), key_2, *data.signature()),
        ),
        (
            "a valid ML-DSA-65 signature and an Ed25519 signature with a bit flipped",
            with_signatures(ed_flipped, ml_sig),
        ),
        (
            "a valid Ed25519 signature and an ML-DSA-65 signature with a bit flipped",
            with_signatures(ed_sig, ml_flipped),
        ),
        (
            "an ML-DSA-65 signature whose hint does not decode",
            with_signatures(ed_sig, bad_hint),
        ),
        (
            "the ML-DSA-65 public key and its signature removed after signing",
            stripped,
        ),
        (
            "S not less than L",
            with_signature(
                ed25519_only.clone(),
                *ed_data.key(),
                ed25519_signature(high_s),
            ),
        ),
        (
            "the neutral element as key and R, with S = 0",
            with_signature(
                ed25519_only.clone(),
                ed25519_key(neutral),
                ed25519_signature([neutral, [0; 32]].concat().try_into().unwrap()),
            ),
        ),
        ("a key with a small-order component", mixed_key),
        (
            "R with a small-order component",
            sign_by_hand(call(), a, zero, r, torsion),
        ),
    ];

    let mut out = Vec::new();
    for (name, secret, audience, envelope) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        let key = signed::public_key(&secret);
        let receiver: Vec<Key> = audience.into_iter().collect();
        assert_eq!(signed::verify(&decoded, &receiver), Ok(Some(key)), "{name}");
        let signed_bytes = signed::signed_bytes(&decoded, &key, audience.as_ref());
        let mut v = json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "secret_key": secret_json(&secret),
            "key": key.to_string(),
            "signed_bytes": hex(&signed_bytes),
            "request_hash": decoded.request_hash().to_string(),
        });
        if let Some(audience) = audience {
            v["receiver"] = json!(audience.to_string());
        }
        out.push(v);
    }
    let malformed = malformed.into_iter().map(|(name, data)| {
        let envelope = carrying(signed::NAMESPACE, cbor::encode(&data));
        (name, "invalid", envelope)
    });
    let bad = bad_signatures
        .into_iter()
        .map(|(name, envelope)| (name, "signature", envelope));
    let misaddressed = ("a call for another receiver", "audience", addressed);
    for (name, error, envelope) in malformed.chain(bad).chain([misaddressed]) {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        let kind = match signed::verify(&decoded, &[key_1]) {
            Err(signed::Discard::BadSignature) => "signature",
            Err(signed::Discard::WrongAudience) => "audience",
            Err(signed::Discard::Invalid(_)) => "invalid",
            Ok(_) => panic!("accepted: {name}"),
        };
        assert_eq!(kind, error, "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": false,
            "error": error,
            "receiver": key_1.to_string(),
        }));
    }
    json!({
        "description": "The signed/v1 extension. Every vector is a valid envelope under the core. A key's text form, in `key` and `receiver`, is the hex of its encoding. For a valid vector, the data under `signed/v1` in `ext` decodes and re-encodes to the same bytes; `signed_bytes` are the bytes signed; every signature verifies under its public key of `key`; signing `signed_bytes` with each seed of `secret_key` gives the same signature, Ed25519 as RFC 8032, Section 5.1.6 (https://www.rfc-editor.org/rfc/rfc8032#section-5.1.6) specifies, and ML-DSA-65 by ML-DSA.KeyGen_internal from the seed, then the deterministic variant of ML-DSA.Sign of FIPS 204 with the empty context string; and `request_hash` is the SHA-256 digest of the envelope's bytes. For an invalid vector, a receiver that implements the extension MUST discard the message; `error` is `invalid` if the data violates the encoding profile, does not match spec/signed-v1.cddl, or has signatures for other algorithms than its key, and `signature` if a signature does not verify. A vector with `receiver` is processed by a receiver whose only key is `receiver`, and one without it by a receiver with no key; `error` is `audience` if the data names an audience that is not a key of the receiver.",
        "vectors": out,
    })
}

/// A check run, the form of a check receipt that earlier versions of the protocol wrote, signed
/// by `secret` as they signed one. A node reads a check run and never signs one, so only these
/// vectors make one.
pub fn sign_check_run(
    construction: Hash,
    goal: Hash,
    checker: Hash,
    verdict: CheckResult,
    secret: &SecretKey,
) -> CheckRun {
    let key = signed::public_key(secret);
    let mut run = CheckRun {
        construction,
        goal,
        checker,
        verdict,
        signed: Vec::new(),
    };
    let signature =
        signed::sign_bytes(secret, &signed::check_run_signed_bytes(&run, &key)).unwrap();
    run.signed = Signed::new(key, None, signature).unwrap().encode();
    run
}

fn check_run(verdict: CheckResult, secret: &SecretKey) -> CheckRun {
    sign_check_run(
        complete().content_hash(),
        example_goal().content_hash(),
        checker().content_hash(),
        verdict,
        secret,
    )
}

/// The check run of the vectors: the checker passed the complete construction against the goal.
pub fn example_check_run() -> CheckRun {
    check_run(CheckResult::Passed, &ed25519_1())
}

/// The key that signed a check receipt or a check run.
fn verify_receipt(object: &Object) -> Result<Key, signed::Discard> {
    match object {
        Object::CheckReceipt(r) => signed::verify_check_receipt(r),
        Object::CheckRun(r) => signed::verify_check_run(r),
        _ => panic!("neither a check receipt nor a check run"),
    }
}

/// The bytes that the signatures of a check receipt or a check run by `key` cover.
fn receipt_signed_bytes(object: &Object, key: &Key) -> Vec<u8> {
    match object {
        Object::CheckReceipt(r) => signed::check_receipt_signed_bytes(r, key),
        Object::CheckRun(r) => signed::check_run_signed_bytes(r, key),
        _ => panic!("neither a check receipt nor a check run"),
    }
}

pub fn check_receipt_vectors() -> Json {
    let sign = |result, secret: &SecretKey| {
        signed::sign_check_receipt(
            complete().content_hash(),
            example_goal().content_hash(),
            checker().content_hash(),
            result,
            secret,
        )
        .unwrap()
    };
    let by_ed25519 = example_check_receipt();
    let by_hybrid = sign(CheckResult::Passed, &hybrid_1());
    let valid = vec![
        (
            "a check receipt signed by an Ed25519 key alone",
            ed25519_1(),
            Object::CheckReceipt(by_ed25519.clone()),
        ),
        (
            "a failed check receipt signed by an Ed25519 key alone",
            ed25519_1(),
            Object::CheckReceipt(sign(CheckResult::Failed, &ed25519_1())),
        ),
        (
            "a check receipt signed by a key of both algorithms",
            hybrid_1(),
            Object::CheckReceipt(by_hybrid.clone()),
        ),
        (
            "a check receipt signed by an ML-DSA-65 key alone",
            ml_dsa_1(),
            Object::CheckReceipt(sign(CheckResult::Passed, &ml_dsa_1())),
        ),
        (
            "a check run, read as a check receipt, signed by an Ed25519 key alone under cronch/check-run/v1",
            ed25519_1(),
            Object::CheckRun(example_check_run()),
        ),
        (
            "a failed check run, read as a check receipt, signed by a key of both algorithms",
            hybrid_1(),
            Object::CheckRun(check_run(CheckResult::Failed, &hybrid_1())),
        ),
    ];

    let data = Signed::decode(&by_hybrid.signed).unwrap();
    let ed_key = *data.key().ed25519().unwrap();
    let ed_sig = *data.signature().ed25519().unwrap();
    let ml_sig = *data.signature().ml_dsa_65().unwrap();
    let key = || item(&data.key().encode());
    let signature = || item(&data.signature().encode());
    let malformed = vec![
        ("signed that is not a map", b(&ed_key)),
        ("signed without signature", m(vec![("key", key())])),
        ("signed without key", m(vec![("signature", signature())])),
        (
            "signed with an audience",
            m(vec![
                ("key", key()),
                ("audience", key()),
                ("signature", signature()),
            ]),
        ),
        (
            "a key of both algorithms with only an Ed25519 signature",
            m(vec![
                ("key", key()),
                ("signature", m(vec![(ED25519, b(&ed_sig))])),
            ]),
        ),
    ];
    let malformed = malformed
        .into_iter()
        .map(|(name, data)| (name, cbor::encode(&data)))
        .chain([("signed that is not in the encoding profile", vec![0xff])])
        .map(|(name, signed)| {
            let receipt = CheckReceipt {
                signed,
                ..by_hybrid.clone()
            };
            (name, "invalid", Object::CheckReceipt(receipt))
        });

    let flipped = |ed: bool| {
        let (mut ed_sig, mut ml_sig) = (ed_sig, ml_sig);
        if ed {
            ed_sig[0] ^= 1;
        } else {
            ml_sig[0] ^= 1;
        }
        let signature = Signatures::new(Some(ed_sig), Some(ml_sig)).unwrap();
        CheckReceipt {
            signed: Signed::new(*data.key(), None, signature).unwrap().encode(),
            ..by_hybrid.clone()
        }
    };
    let signed_under = |prefix: &[u8]| {
        let secret = ed25519_1();
        let key = signed::public_key(&secret);
        let mut message = prefix.to_vec();
        let bytes = signed::check_receipt_signed_bytes(&by_ed25519, &key);
        message.extend_from_slice(&bytes[signed::CHECK_RECEIPT_PREFIX.len()..]);
        let signature = signed::sign_bytes(&secret, &message).unwrap();
        CheckReceipt {
            signed: Signed::new(key, None, signature).unwrap().encode(),
            ..by_ed25519.clone()
        }
    };
    let run_under_receipt_prefix = {
        let secret = ed25519_1();
        let key = signed::public_key(&secret);
        let run = example_check_run();
        let mut message = signed::CHECK_RECEIPT_PREFIX.to_vec();
        let bytes = signed::check_run_signed_bytes(&run, &key);
        message.extend_from_slice(&bytes[signed::CHECK_RUN_PREFIX.len()..]);
        let signature = signed::sign_bytes(&secret, &message).unwrap();
        CheckRun {
            signed: Signed::new(key, None, signature).unwrap().encode(),
            ..run
        }
    };
    let bad = vec![
        (
            "the result changed after signing",
            Object::CheckReceipt(CheckReceipt {
                result: CheckResult::Failed,
                ..by_ed25519.clone()
            }),
        ),
        (
            "the goal changed after signing",
            Object::CheckReceipt(CheckReceipt {
                goal: checker().content_hash(),
                ..by_ed25519.clone()
            }),
        ),
        (
            "the checker changed after signing",
            Object::CheckReceipt(CheckReceipt {
                checker: complete().content_hash(),
                ..by_ed25519.clone()
            }),
        ),
        (
            "the construction changed after signing",
            Object::CheckReceipt(CheckReceipt {
                construction: checker().content_hash(),
                ..by_ed25519.clone()
            }),
        ),
        (
            "the signatures of another key",
            Object::CheckReceipt(CheckReceipt {
                signed: Signed::new(signed::public_key(&hybrid_2()), None, *data.signature())
                    .unwrap()
                    .encode(),
                ..by_hybrid.clone()
            }),
        ),
        (
            "a valid ML-DSA-65 signature and an Ed25519 signature with a bit flipped",
            Object::CheckReceipt(flipped(true)),
        ),
        (
            "a valid Ed25519 signature and an ML-DSA-65 signature with a bit flipped",
            Object::CheckReceipt(flipped(false)),
        ),
        (
            "signed under the prefix of an envelope, cronch/signed/v1",
            Object::CheckReceipt(signed_under(signed::PREFIX)),
        ),
        (
            "a check receipt signed under the prefix of a check run, cronch/check-run/v1",
            Object::CheckReceipt(signed_under(signed::CHECK_RUN_PREFIX)),
        ),
        (
            "a check run signed under the prefix of a check receipt, cronch/check-receipt/v1",
            Object::CheckRun(run_under_receipt_prefix),
        ),
        (
            "a check run whose verdict changed after signing",
            Object::CheckRun(CheckRun {
                verdict: CheckResult::Failed,
                ..example_check_run()
            }),
        ),
    ]
    .into_iter()
    .map(|(name, object)| (name, "signature", object));

    let mut out = Vec::new();
    for (name, secret, object) in valid {
        let bytes = object.encode();
        let decoded = Object::decode(&bytes).unwrap();
        let key = signed::public_key(&secret);
        assert_eq!(verify_receipt(&decoded), Ok(key), "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "secret_key": secret_json(&secret),
            "key": key.to_string(),
            "signed_bytes": hex(&receipt_signed_bytes(&decoded, &key)),
            "hash": decoded.content_hash().to_string(),
        }));
    }
    for (name, error, object) in malformed.chain(bad) {
        let bytes = object.encode();
        let decoded = Object::decode(&bytes).expect(name);
        let kind = match verify_receipt(&decoded) {
            Err(signed::Discard::BadSignature) => "signature",
            Err(signed::Discard::Invalid(_)) => "invalid",
            Err(signed::Discard::WrongAudience) | Ok(_) => panic!("accepted: {name}"),
        };
        assert_eq!(kind, error, "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": false,
            "error": error,
        }));
    }
    json!({
        "description": "The signatures of check receipts (spec/signed-v1.md, Section 10). Every vector is a valid check receipt, or a valid check run, under the core. A check run is the form of a check receipt that earlier versions of the protocol wrote, and a node reads it as a check receipt, with the signed bytes of Section 10.4, under the prefix cronch/check-run/v1. A key's text form, in `key`, is the hex of its encoding. For a valid vector, the content of `signed` decodes and re-encodes to the same bytes; `signed_bytes` are the bytes signed; every signature verifies under its public key of `key`; signing `signed_bytes` with each seed of `secret_key` gives the same signature, as for the vectors of signed-v1.json; and `hash` is the object's content hash. For an invalid vector, the signatures do not verify, and a node MUST NOT trust the check receipt; `error` is `invalid` if the content of `signed` violates the encoding profile, does not match the rule `check-receipt-signed` of spec/signed-v1.cddl, or has signatures for other algorithms than its key, and `signature` if a signature does not verify.",
        "vectors": out,
    })
}

/// A Lean checker for the example language: the program and the sources it was built from are
/// stand-ins, as content hashes of bytes.
/// The example tool with another role, signed by the same key.
pub fn example_tool_as(role: &str) -> Tool {
    sign_tool(role, &ed25519_1())
}

fn sign_tool(role: &str, secret: &SecretKey) -> Tool {
    signed::sign_tool(
        role,
        example_goal().language,
        Hash::of(b"the checker's program"),
        Hash::of(b"the sources it was built from"),
        secret,
    )
    .unwrap()
}

pub fn tool_vectors() -> Json {
    let by_ed25519 = sign_tool(role::CHECKER, &ed25519_1());
    let by_hybrid = sign_tool(role::CHECKER, &hybrid_1());
    let valid = vec![
        (
            "a checker signed by an Ed25519 key alone",
            ed25519_1(),
            by_ed25519.clone(),
        ),
        (
            "a translator signed by a key of both algorithms",
            hybrid_1(),
            sign_tool(role::TRANSLATOR, &hybrid_1()),
        ),
        (
            "an elaborator signed by an ML-DSA-65 key alone",
            ml_dsa_1(),
            sign_tool(role::ELABORATOR, &ml_dsa_1()),
        ),
        (
            "a role defined later, which a node that doesn't know it ignores",
            ed25519_1(),
            sign_tool("compiler", &ed25519_1()),
        ),
    ];
    let as_check_run = {
        let secret = ed25519_1();
        let key = signed::public_key(&secret);
        let mut message = signed::CHECK_RUN_PREFIX.to_vec();
        let bytes = signed::tool_signed_bytes(&by_ed25519, &key);
        message.extend_from_slice(&bytes[signed::TOOL_PREFIX.len()..]);
        let signature = signed::sign_bytes(&secret, &message).unwrap();
        Tool {
            signed: Signed::new(key, None, signature).unwrap().encode(),
            ..by_ed25519.clone()
        }
    };
    let bad = vec![
        (
            "the role changed after signing",
            Tool {
                role: role::TRANSLATOR.into(),
                ..by_ed25519.clone()
            },
        ),
        (
            "the language changed after signing",
            Tool {
                language: Hash::of(b"another language"),
                ..by_ed25519.clone()
            },
        ),
        (
            "the program changed after signing",
            Tool {
                program: Hash::of(b"another program"),
                ..by_ed25519.clone()
            },
        ),
        (
            "the sources changed after signing",
            Tool {
                built_from: Hash::of(b"other sources"),
                ..by_ed25519.clone()
            },
        ),
        (
            "the signatures of another key",
            Tool {
                signed: {
                    let data = Signed::decode(&by_hybrid.signed).unwrap();
                    Signed::new(signed::public_key(&hybrid_2()), None, *data.signature())
                        .unwrap()
                        .encode()
                },
                ..by_hybrid.clone()
            },
        ),
        (
            "signed under the prefix of a check run, cronch/check-run/v1",
            as_check_run,
        ),
    ];

    let mut out = Vec::new();
    for (name, secret, tool) in valid {
        let bytes = tool.encode();
        let decoded = Tool::decode(&bytes).unwrap();
        let key = signed::public_key(&secret);
        assert_eq!(signed::verify_tool(&decoded), Ok(key), "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "secret_key": secret_json(&secret),
            "key": key.to_string(),
            "signed_bytes": hex(&signed::tool_signed_bytes(&decoded, &key)),
            "hash": decoded.content_hash().to_string(),
        }));
    }
    for (name, tool) in bad {
        let bytes = tool.encode();
        let decoded = Tool::decode(&bytes).expect(name);
        assert_eq!(
            signed::verify_tool(&decoded),
            Err(signed::Discard::BadSignature),
            "{name}"
        );
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": false,
            "error": "signature",
        }));
    }
    json!({
        "description": "The signatures of tools (spec/signed-v1.md, Section 11). Every vector is a valid tool under the core. As for signed-v1-check-receipts.json, with the prefix cronch/tool/v1: for a valid vector, `signed_bytes` are the bytes signed, every signature verifies under its public key of `key`, and `hash` is the tool's content hash. For an invalid vector, a signature does not verify, and a node MUST NOT take the tool as its signer's.",
        "vectors": out,
    })
}

/// A checker for the example language, signed by an Ed25519 key.
pub fn example_tool() -> Tool {
    sign_tool(role::CHECKER, &ed25519_1())
}
