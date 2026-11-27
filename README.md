# Cronch Federation Protocol

The Cronch federation protocol allows a party to request work toward a goal from another party,
and to verify the results independently. Participants, called **nodes**, may be language models,
theorem provers, solvers, people, or platforms. They exchange **goals**, which state what is to be
constructed, and **constructions**, which propose solutions and may leave obligations open as
**holes**. A receiver does not rely on any claim made by a sender: it checks every result with a
checker of its own choosing.

The core of the protocol consists of three object types, a message envelope with an extension
mechanism, two calls (`solve` and `fetch`), a canonical encoding based on CBOR, and content hashes
under which objects form a Merkle directed acyclic graph. All other functionality is provided by
extensions.

## Repository Contents

| Path                    | Contents                                                          |
| ----------------------- | ----------------------------------------------------------------- |
| `spec/core.md`          | The core specification (normative).                               |
| `spec/core.cddl`        | The structure of messages and headers in CDDL (normative).        |
| `spec/inclusion-v1.*`   | The `inclusion/v1` extension: proofs of inclusion (normative).    |
| `vectors/`              | Conformance test vectors.                                         |
| `rust/cronch-protocol/` | The reference implementation, in Rust.                           |

## Reference Implementation

The reference implementation is a `no_std` Rust library that also builds for WebAssembly. It
requires Rust 1.88 or later; development and CI use the toolchain pinned in
`rust/rust-toolchain.toml`.

```rust
use cronch_protocol::{Call, Envelope, Goal, Payload};

let goal = Goal {
    spec_lang: "lean4@4.35.0".into(),
    spec: "∀ (a b : Nat), a + b = b + a".into(),
    context: Default::default(),
};
let nonce = random_bytes::<16>(); // from a cryptographically secure source
let request = Envelope::new(nonce.to_vec(), Payload::Call(Call::Solve(goal)));
let bytes = request.encode();
let request_hash = request.request_hash();
let decoded = Envelope::decode(&bytes)?;
```

### Formal Verification

The CBOR layer (`src/cbor/`) is formally verified with
[Verus](https://github.com/verus-lang/verus). The following properties are proved:

- **Totality:** the decoder terminates on every input without panicking or overflowing.
- **Canonicity:** every input the decoder accepts is the unique encoding of a well-formed value
  (`theorem_canonical`).
- **Round trip:** the decoder accepts the encoding of every well-formed value and returns that
  value; consequently, the encoding is injective (`theorem_round_trip`, `theorem_injective`).
- **Encoder correctness:** the encoder produces exactly the specified encoding.

The typed layer (objects, messages and hashes) is not yet verified. It is tested against the
conformance vectors and by fuzzing.

### Building and Testing

```sh
cd rust
cargo test                                      # unit tests, test vectors, CDDL validation
python3 ../vectors/check.py                     # vectors against an independent implementation
cargo build --target wasm32-unknown-unknown     # WebAssembly build
PATH="$(../scripts/install-verus.sh):$PATH" cargo verus verify   # proofs (Linux x86-64)
```

Verus is required only to check the proofs, not to build or use the library. The Verus release
is pinned in `rust/verus-version`.

## License

The specification (`spec/`) is licensed under [CC BY 4.0](LICENSE-SPEC). All other material,
including the code and the test vectors, is licensed under the [Apache License 2.0](LICENSE).

## Status

This is a draft of version 1 of the core. Specifications for the standard extensions
(`signed/v1`, `reuse/v1`, `deadline/v1`, `budget/v1`, `jobs/v1` and `execution/v1`) are in
preparation. The `inclusion/v1` extension is specified in `spec/inclusion-v1.md`.
