//! The node descriptor vectors of the HTTP transport.

use super::{arr, b, hex, m, mh, t, u, unhex, Json};
use cronch_protocol::cbor::{self, Value};
use cronch_protocol::http::Descriptor;
use cronch_protocol::{Hash, Key};
use serde_json::json;
use std::collections::BTreeSet;

const ENDPOINT: &str = "https://node.example/";

/// 16 MiB, the reference node's limit.
const MAX_MESSAGE_BYTES: u64 = 16 * 1024 * 1024;

fn texts(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn descriptor(endpoint: &str, extensions: &[&str], languages: &[Hash], keys: &[Key]) -> Descriptor {
    sized(endpoint, extensions, languages, keys, MAX_MESSAGE_BYTES)
}

fn sized(
    endpoint: &str,
    extensions: &[&str],
    languages: &[Hash],
    keys: &[Key],
    max_message_bytes: u64,
) -> Descriptor {
    hosting(
        endpoint,
        extensions,
        keys,
        max_message_bytes,
        languages,
        &[],
    )
}

fn hosting(
    endpoint: &str,
    extensions: &[&str],
    keys: &[Key],
    max_message_bytes: u64,
    languages: &[Hash],
    logs: &[Hash],
) -> Descriptor {
    Descriptor::new(
        endpoint.to_string(),
        BTreeSet::from([1]),
        texts(extensions),
        languages.iter().copied().collect(),
        keys.iter().copied().collect(),
        max_message_bytes,
        logs.iter().copied().collect(),
    )
    .unwrap()
}

/// A node that hosts `logs`, signing with the key of their host.
fn host_of(logs: &[Hash]) -> Descriptor {
    let host = super::exchange_v1::key_of(super::exchange_log::HOST);
    hosting(
        ENDPOINT,
        &["exchange/v1", "signed/v1"],
        &[host],
        1024 * 1024,
        &[],
        logs,
    )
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
        ("max_message_bytes", u(MAX_MESSAGE_BYTES)),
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
    let log = super::exchange_log::example_log();
    let other_log = super::exchange_log::microsecond_log();
    let (low, high) = (log.min(other_log), log.max(other_log));
    let exchange = || ("extensions", Some(arr(vec![t("exchange/v1")])));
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
        (
            "a node that takes messages of up to 1 MiB",
            sized(ENDPOINT, &[], &[], &[], 1024 * 1024),
        ),
        (
            "a size past 32 bits",
            sized(ENDPOINT, &[], &[], &[], 1 << 32),
        ),
        (
            "an http endpoint on 127.0.0.1, with a port",
            descriptor("http://127.0.0.1:8787/", &["signed/v1"], &[], &[key_a]),
        ),
        (
            "an http endpoint on [::1]",
            descriptor("http://[::1]/", &[], &[], &[]),
        ),
        (
            "an http endpoint on localhost, with a port and a path",
            descriptor("http://localhost:8080/cronch", &[], &[], &[]),
        ),
        (
            "a node that hosts the log of exchange-v1-log.json's first vector",
            host_of(&[log]),
        ),
        (
            "a node that hosts two logs, in ascending order",
            host_of(&[log, other_log]),
        ),
    ];
    let version = |n: u64| u(n);
    let invalid: Vec<(&str, Vec<u8>)> = vec![
        (
            "an http endpoint",
            by_hand(vec![("endpoint", Some(t("http://node.example/")))]),
        ),
        (
            "an http endpoint on another loopback address",
            by_hand(vec![("endpoint", Some(t("http://127.0.0.2/")))]),
        ),
        (
            "an http endpoint on a host that starts with localhost",
            by_hand(vec![("endpoint", Some(t("http://localhost.example/")))]),
        ),
        (
            "an http endpoint on localhost in capitals",
            by_hand(vec![("endpoint", Some(t("http://LOCALHOST/")))]),
        ),
        (
            "an http endpoint on 127.0.0.1 with userinfo",
            by_hand(vec![("endpoint", Some(t("http://user@127.0.0.1/")))]),
        ),
        (
            "an http endpoint on 127.0.0.1 with an empty port",
            by_hand(vec![("endpoint", Some(t("http://127.0.0.1:/")))]),
        ),
        (
            "an http endpoint on 127.0.0.1 with a port that isn't digits",
            by_hand(vec![("endpoint", Some(t("http://127.0.0.1:http/")))]),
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
            links.sort_by_key(cbor::encode);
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
        (
            "without max_message_bytes",
            by_hand(vec![("max_message_bytes", None)]),
        ),
        // The size 16777216 (`1a01000000`) replaced by -1 (`20`).
        ("a negative max_message_bytes", {
            let canonical = hex(&by_hand(vec![]));
            let size = "6d61785f6d6573736167655f62797465731a01000000";
            assert!(canonical.contains(size));
            unhex(&canonical.replace(size, "6d61785f6d6573736167655f627974657320"))
        }),
        (
            "max_message_bytes as text",
            by_hand(vec![("max_message_bytes", Some(t("16777216")))]),
        ),
        (
            "logs that list no log",
            by_hand(vec![exchange(), ("logs", Some(arr(vec![])))]),
        ),
        (
            "logs without exchange/v1 among the extensions",
            by_hand(vec![("logs", Some(arr(vec![mh(&log)])))]),
        ),
        (
            "logs out of order",
            by_hand(vec![
                exchange(),
                ("logs", Some(arr(vec![mh(&high), mh(&low)]))),
            ]),
        ),
        (
            "a log repeated",
            by_hand(vec![
                exchange(),
                ("logs", Some(arr(vec![mh(&log), mh(&log)]))),
            ]),
        ),
        (
            "a log by its link, not its hash",
            by_hand(vec![exchange(), ("logs", Some(arr(vec![log.to_link()])))]),
        ),
        (
            "logs as one hash, not a list",
            by_hand(vec![exchange(), ("logs", Some(mh(&log)))]),
        ),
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
            "max_message_bytes": d.max_message_bytes(),
            "logs": d.logs().iter().map(Hash::to_string).collect::<Vec<_>>(),
        }));
    }
    for (name, bytes) in invalid {
        assert!(Descriptor::decode(&bytes).is_err(), "accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": "invalid" }));
    }
    json!({
        "description": "Node descriptors of the HTTP transport (spec/transports/http.md, Section 4). A valid vector decodes, re-encodes to the same bytes, and states `endpoint`, `versions`, `extensions`, `languages` (each as the text form of its link), `keys` (each key as hex), the lists as sets, `max_message_bytes`, and `logs` (each the text form of a log's name), empty if the descriptor has none. A receiver MUST reject an invalid vector; `error` is `invalid`.",
        "vectors": out,
    })
}
