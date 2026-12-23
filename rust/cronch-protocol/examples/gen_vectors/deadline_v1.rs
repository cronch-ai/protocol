//! The `deadline/v1` vectors.

use super::{carrying, example_goal, hex, m, nonce, t, u, unhex, Json};
use cronch_protocol::cbor;
use cronch_protocol::{deadline, Call, Deadline, Envelope, Payload, Solve};
use serde_json::json;

pub fn vectors() -> Json {
    let ms = |n: u64| Deadline::from_millis(n).unwrap();
    let valid = vec![
        ("a deadline of one minute", ms(60_000), false),
        ("a required deadline", ms(60_000), true),
        ("1 ms, the shortest", ms(1), false),
        ("2^64 - 1 ms, the longest", ms(u64::MAX), false),
    ];
    let timeout = |n: u64| cbor::encode(&m(vec![("timeout_ms", u(n))]));
    let invalid: Vec<(&str, Vec<u8>)> = vec![
        ("zero", timeout(0)),
        ("a bare integer, not a map", cbor::encode(&u(60_000))),
        ("without timeout_ms", cbor::encode(&m(vec![]))),
        (
            "timeout_ms as text",
            cbor::encode(&m(vec![("timeout_ms", t("60000"))])),
        ),
        (
            "an undefined key",
            cbor::encode(&m(vec![("timeout_ms", u(60_000)), ("start", u(0))])),
        ),
        (
            "seconds, under another key",
            cbor::encode(&m(vec![("timeout_s", u(60))])),
        ),
        // `{"timeout_ms": 60000}`, with the integer in eight bytes rather than four.
        (
            "data not in the encoding profile",
            unhex("a16a74696d656f75745f6d731b000000000000ea60"),
        ),
        (
            "data followed by another byte",
            [timeout(60_000), vec![0x00]].concat(),
        ),
        ("empty data", vec![]),
    ];
    let mut out = Vec::new();
    for (name, deadline, required) in valid {
        let mut envelope = Envelope::new(
            nonce(),
            Payload::Call(Call::Solve(Solve::new(example_goal()))),
        );
        deadline.attach(&mut envelope, required);
        let bytes = envelope.encode();
        let decoded = Envelope::decode(&bytes).unwrap();
        assert_eq!(Deadline::of(&decoded), Ok(Some(deadline)), "{name}");
        out.push(json!({
            "name": name,
            "hex": hex(&bytes),
            "valid": true,
            "timeout_ms": deadline.timeout_ms.get(),
        }));
    }
    for (name, data) in invalid {
        let bytes = carrying(deadline::NAMESPACE, data).encode();
        let decoded = Envelope::decode(&bytes).expect(name);
        assert!(Deadline::of(&decoded).is_err(), "accepted: {name}");
        out.push(json!({ "name": name, "hex": hex(&bytes), "valid": false, "error": "invalid" }));
    }
    json!({
        "description": "The deadline/v1 extension. Every vector is a valid envelope under the core. For a valid vector, the data under `deadline/v1` in `ext` decodes, re-encodes to the same bytes, and states the timeout `timeout_ms`. For an invalid vector, the data is not valid deadline/v1 data, and a receiver that implements the extension MUST discard the message; `error` is `invalid`.",
        "vectors": out,
    })
}
