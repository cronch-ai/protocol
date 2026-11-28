//! The `signed/v1` vectors.

use super::{b, carrying, hex, lean_goal, m, nonce, t, unhex, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::{signed, Deadline, PublicKey, Signed};
use cronch_protocol::{Call, Construction, Envelope, Holes, Object, Outcome, Payload, Response};
use curve25519_dalek::constants::{ED25519_BASEPOINT_POINT, EIGHT_TORSION};
use curve25519_dalek::{EdwardsPoint, Scalar};
use serde_json::json;
use sha2::{Digest, Sha512};
use std::collections::BTreeSet;

/// The private keys of <https://www.rfc-editor.org/rfc/rfc8032#section-7.1>, tests 1 and 2.
const SECRET_1: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const SECRET_2: &str = "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb";

fn secret(hex: &str) -> [u8; 32] {
    unhex(hex).try_into().unwrap()
}

/// `envelope` with `signed/v1` data of `key` and `signature`.
fn with_signature(mut envelope: Envelope, key: [u8; 32], signature: [u8; 64]) -> Envelope {
    let data = Signed {
        key: PublicKey(key),
        audience: None,
        signature,
    }
    .encode();
    envelope.ext.insert(signed::NAMESPACE.to_string(), data);
    envelope
}

/// Signs `envelope` with key `[a]B + a_torsion` and R = `[r]B + r_torsion`.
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
        .chain_update(signed::signed_bytes(&envelope, &PublicKey(key), None))
        .finalize()
        .into();
    let k = Scalar::from_bytes_mod_order_wide(&digest);
    let s = r + k * a;
    let mut signature = [0u8; 64];
    signature[..32].copy_from_slice(&big_r);
    signature[32..].copy_from_slice(s.as_bytes());
    with_signature(envelope, key, signature)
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

pub fn vectors() -> Json {
    let goal = lean_goal();
    let call = || Envelope::new(nonce(), Payload::Call(Call::Solve(goal.clone())));

    let key_1 = signed::public_key(&secret(SECRET_1));
    let key_2 = signed::public_key(&secret(SECRET_2));

    let mut plain = call();
    signed::sign(&mut plain, &secret(SECRET_1), None, false);

    let mut addressed = call();
    addressed.nonce[15] ^= 0xff;
    signed::sign(&mut addressed, &secret(SECRET_1), Some(key_2), true);

    let mut critical = call();
    Deadline::from_millis(60_000)
        .unwrap()
        .attach(&mut critical, true);
    signed::sign(&mut critical, &secret(SECRET_1), None, true);

    let mut response = Envelope::new(
        (16u8..32).collect(),
        Payload::Response(Response {
            request: critical.request_hash(),
            result: Outcome::Object(Object::Construction(Construction {
                goal: goal.content_hash(),
                term: b"Nat.add_comm".to_vec(),
                holes: Holes::new(),
                deps: BTreeSet::new(),
            })),
        }),
    );
    signed::sign(&mut response, &secret(SECRET_2), Some(key_1), false);

    let valid = vec![
        ("a signed call", SECRET_1, None, plain.clone()),
        (
            "a signed call, critical, with a critical deadline",
            SECRET_1,
            None,
            critical,
        ),
        (
            "a signed call for an audience, critical",
            SECRET_1,
            Some(key_2),
            addressed.clone(),
        ),
        (
            "a signed response to the critical signed call, for its signer",
            SECRET_2,
            Some(key_1),
            response,
        ),
    ];

    let data = Signed::of(&plain).unwrap().unwrap();
    let key = data.key.0;
    let signature = data.signature;
    let malformed: Vec<(&str, Value)> = vec![
        ("data that is not a map", b(&key)),
        ("without signature", m(vec![("key", b(&key))])),
        ("without key", m(vec![("signature", b(&signature))])),
        (
            "a key of 31 bytes",
            m(vec![("key", b(&key[..31])), ("signature", b(&signature))]),
        ),
        (
            "a signature of 63 bytes",
            m(vec![("key", b(&key)), ("signature", b(&signature[..63]))]),
        ),
        (
            "the key as text",
            m(vec![
                ("key", t(&PublicKey(key).to_string())),
                ("signature", b(&signature)),
            ]),
        ),
        (
            "an audience of 31 bytes",
            m(vec![
                ("key", b(&key)),
                ("audience", b(&key[..31])),
                ("signature", b(&signature)),
            ]),
        ),
        (
            "an undefined key",
            m(vec![
                ("key", b(&key)),
                ("signature", b(&signature)),
                ("alg", t("ed25519")),
            ]),
        ),
    ];

    let mut readdressed = addressed.clone();
    let mut data = Signed::of(&readdressed).unwrap().unwrap();
    data.audience = Some(key_1);
    readdressed
        .ext
        .insert(signed::NAMESPACE.to_string(), data.encode());
    let mut unaddressed = addressed.clone();
    data.audience = None;
    unaddressed
        .ext
        .insert(signed::NAMESPACE.to_string(), data.encode());
    let mut tampered = plain.clone();
    tampered.nonce[0] ^= 1;
    let mut made_critical = plain.clone();
    made_critical.critical.insert(signed::NAMESPACE.to_string());
    let mut high_s = signature;
    high_s[32..].copy_from_slice(&plus_order(&signature[32..]));
    let neutral = {
        let mut point = [0u8; 32];
        point[0] = 1;
        point
    };
    let a = Scalar::from_bytes_mod_order(secret(SECRET_1));
    let r = Scalar::from_bytes_mod_order(secret(SECRET_2));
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
        ("signed/v1 made critical after signing", made_critical),
        ("the audience changed after signing", readdressed),
        ("the audience removed after signing", unaddressed),
        (
            "the signature of another key",
            with_signature(
                plain.clone(),
                signed::public_key(&secret(SECRET_2)).0,
                signature,
            ),
        ),
        (
            "S not less than L",
            with_signature(plain.clone(), key, high_s),
        ),
        (
            "the neutral element as key and R, with S = 0",
            with_signature(
                plain.clone(),
                neutral,
                [neutral, [0; 32]].concat().try_into().unwrap(),
            ),
        ),
        ("a key with a small-order component", mixed_key),
        (
            "R with a small-order component",
            sign_by_hand(call(), a, zero, r, torsion),
        ),
    ];

    let mut out = Vec::new();
    for (name, secret_hex, audience, envelope) in valid {
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        let key = signed::public_key(&secret(secret_hex));
        let receiver: Vec<PublicKey> = audience.into_iter().collect();
        assert_eq!(signed::verify(&decoded, &receiver), Ok(Some(key)), "{name}");
        let signed_bytes = signed::signed_bytes(&decoded, &key, audience.as_ref());
        let mut v = json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "secret_key": secret_hex,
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
        "description": "The signed/v1 extension. Every vector is a valid envelope under the core. For a valid vector, the data under `signed/v1` in `ext` decodes and re-encodes to the same bytes; `signed_bytes` are the bytes signed; the signature verifies under `key`; signing `signed_bytes` with `secret_key` as RFC 8032, Section 5.1.6 (https://www.rfc-editor.org/rfc/rfc8032#section-5.1.6) specifies gives the same signature; and `request_hash` is the SHA-256 digest of the envelope's bytes. For an invalid vector, a receiver that implements the extension MUST discard the message; `error` is `invalid` if the data violates the encoding profile or does not match spec/signed-v1.cddl, and `signature` if the signature does not verify. A vector with `receiver` is processed by a receiver whose only key is `receiver`, and one without it by a receiver with no key; `error` is `audience` if the data names an audience that is not a key of the receiver.",
        "vectors": out,
    })
}
