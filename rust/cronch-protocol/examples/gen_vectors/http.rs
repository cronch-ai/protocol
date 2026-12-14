//! The node descriptor vectors of the HTTP transport.

use super::{arr, b, hex, m, t, u, unhex, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::http::Descriptor;
use cronch_protocol::{Hash, Key};
use serde_json::json;
use std::collections::BTreeSet;

const ENDPOINT: &str = "https://node.example/";

fn texts(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn descriptor(endpoint: &str, extensions: &[&str], languages: &[Hash], keys: &[Key]) -> Descriptor {
    Descriptor::new(
        endpoint.to_string(),
        BTreeSet::from([1]),
        texts(extensions),
        languages.iter().copied().collect(),
        keys.iter().copied().collect(),
    )
    .unwrap()
}

/// A descriptor by hand, with `changes` in place of, or besides, its usual fields.
fn by_hand(changes: Vec<(&str, Option<Value>)>) -> Vec<u8> {
    let mut fields: Vec<(&str, Value)> = vec![
        ("type", t("node")),
        ("endpoint", t(ENDPOINT)),
        ("versions", arr(vec![u(1)])),
        ("extensions", arr(vec![t("budget/v1")])),
        ("languages", arr(vec![super::lean4::lean().to_link()])),
        ("keys", arr(vec![])),
    ];
    for (key, value) in changes {
        fields.retain(|(k, _)| *k != key);
        if let Some(value) = value {
            fields.push((key, value));
        }
    }
    cbor::encode(&m(fields))
}

pub fn vectors() -> Json {
    let key_a = Key::new(Some([0x11; 32]), None).unwrap();
    let key_b = Key::new(Some([0x22; 32]), None).unwrap();
    let key_c = Key::new(Some([0x11; 32]), Some([0x33; 1952])).unwrap();
    let item = |k: &Key| cbor::decode(&k.encode()).unwrap();
    let valid = vec![
        (
            "a node that implements nothing beyond the core",
            descriptor(ENDPOINT, &[], &[], &[]),
        ),
        (
            "a node with extensions, a language and a key",
            descriptor(
                "https://node.example/cronch",
                &["budget/v1", "deadline/v1", "signed/v1"],
                &[super::lean4::lean()],
                &[key_a],
            ),
        ),
        (
            "lists in the order of their encodings: shorter first",
            descriptor(
                "https://node.example:8443/",
                &["jobs/v1", "reuse/v1", "budget/v1", "inclusion/v1"],
                &[
                    super::lean4::lean(),
                    super::lean4::lean_2(),
                    super::example_language().content_hash(),
                ],
                &[key_b, key_a],
            ),
        ),
        (
            "a node with an Ed25519 key and a key of both algorithms",
            descriptor(ENDPOINT, &["signed/v1"], &[], &[key_c, key_a]),
        ),
    ];
    let version = |n: u64| u(n);
    let invalid: Vec<(&str, Vec<u8>)> = vec![
        (
            "an http endpoint",
            by_hand(vec![("endpoint", Some(t("http://node.example/")))]),
        ),
        (
            "an endpoint with no authority",
            by_hand(vec![("endpoint", Some(t("https:///x")))]),
        ),
        (
            "an endpoint with no host",
            by_hand(vec![("endpoint", Some(t("https://")))]),
        ),
        (
            "an endpoint with a query and no host",
            by_hand(vec![("endpoint", Some(t("https://?x")))]),
        ),
        (
            "a relative endpoint",
            by_hand(vec![("endpoint", Some(t("/cronch")))]),
        ),
        ("without an endpoint", by_hand(vec![("endpoint", None)])),
        (
            "no versions",
            by_hand(vec![("versions", Some(arr(vec![])))]),
        ),
        (
            "versions out of order",
            by_hand(vec![("versions", Some(arr(vec![version(2), version(1)])))]),
        ),
        (
            "a version repeated",
            by_hand(vec![("versions", Some(arr(vec![version(1), version(1)])))]),
        ),
        (
            "extensions out of order",
            by_hand(vec![(
                "extensions",
                Some(arr(vec![t("deadline/v1"), t("budget/v1")])),
            )]),
        ),
        (
            "extensions in bytewise order, not that of their encodings",
            by_hand(vec![(
                "extensions",
                Some(arr(vec![t("budget/v1"), t("jobs/v1")])),
            )]),
        ),
        (
            "an extension that isn't a namespace",
            by_hand(vec![("extensions", Some(arr(vec![t("budget")])))]),
        ),
        (
            "a language by name",
            by_hand(vec![("languages", Some(arr(vec![t("lean4")])))]),
        ),
        (
            "a language by its content hash as a byte string, not a link",
            by_hand(vec![(
                "languages",
                Some(arr(vec![b(&super::lean4::lean().to_multihash())])),
            )]),
        ),
        ("languages out of order", {
            let mut links = vec![
                super::lean4::lean().to_link(),
                super::lean4::lean_2().to_link(),
            ];
            links.sort_by_key(|l| cbor::encode(l));
            links.reverse();
            by_hand(vec![("languages", Some(arr(links)))])
        }),
        (
            "a language repeated",
            by_hand(vec![(
                "languages",
                Some(arr(vec![
                    super::lean4::lean().to_link(),
                    super::lean4::lean().to_link(),
                ])),
            )]),
        ),
        (
            "spec_langs, the old name",
            by_hand(vec![("spec_langs", Some(arr(vec![t("lean4@4.35.0")])))]),
        ),
        (
            "a key of 31 bytes",
            by_hand(vec![(
                "keys",
                Some(arr(vec![m(vec![("Ed25519", b(&[0x11; 31]))])])),
            )]),
        ),
        (
            "a key that is a bare Ed25519 public key",
            by_hand(vec![("keys", Some(arr(vec![b(&[0x11; 32])])))]),
        ),
        (
            "keys out of order",
            by_hand(vec![("keys", Some(arr(vec![item(&key_b), item(&key_a)])))]),
        ),
        ("without keys", by_hand(vec![("keys", None)])),
        ("another type", by_hand(vec![("type", Some(t("peer")))])),
        (
            "an undefined key",
            by_hand(vec![("name", Some(t("a node")))]),
        ),
        // A descriptor with its version 1 in two bytes rather than one.
        ("a descriptor not in the encoding profile", {
            let canonical = hex(&by_hand(vec![]));
            let versions = "76657273696f6e738101";
            assert!(canonical.contains(versions));
            unhex(&canonical.replace(versions, "76657273696f6e73811801"))
        }),
    ];
    let mut out = Vec::new();
    for (name, d) in valid {
        let bytes = d.encode();
        assert_eq!(Descriptor::decode(&bytes), Ok(d.clone()), "{name}");
        let keys: Vec<String> = d.keys().iter().map(Key::to_string).collect();
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "endpoint": d.endpoint(),
            "versions": d.versions(),
            "extensions": d.extensions(),
            "languages": d.languages().iter().map(Hash::to_string).collect::<Vec<_>>(),
            "keys": keys,
        }));
    }
    for (name, bytes) in invalid {
        assert!(Descriptor::decode(&bytes).is_err(), "accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": "invalid" }));
    }
    json!({
        "description": "Node descriptors of the HTTP transport (spec/transports/http.md, Section 4). A valid vector decodes, re-encodes to the same bytes, and states `endpoint`, `versions`, `extensions`, `languages` (each as the text form of its link) and `keys` (each key as hex), the lists as sets. A receiver MUST reject an invalid vector; `error` is `invalid`.",
        "vectors": out,
    })
}
