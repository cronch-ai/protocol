# The Cronch federation protocol

An open protocol for asking any party to help reach a goal, and getting back work you can check
for yourself. A party (an LLM, a theorem prover, a solver, a person, a whole platform) is a
**node**. Nodes exchange **goals** (what must be constructed) and **constructions** (proposed
solutions, possibly with **holes**, which are goals themselves), and never trust each other's
claims: a receiver checks everything with a checker of its own choice.

The core is small: three kinds of object, one envelope, two calls (`solve` and `fetch`), a
canonical encoding, and content hashes that make every object part of a Merkle DAG. Everything
else is an extension.

## What's here

| Path                    | What it is                                                                 |
| ----------------------- | -------------------------------------------------------------------------- |
| `spec/core.md`          | The core, normative.                                                       |
| `spec/core.cddl`        | The shape of every message and header, in CDDL (RFC 8610). Normative.     |
| `vectors/`              | Conformance vectors: hex, and what an implementation must do with it.      |
| `rust/cronch-protocol/` | The reference implementation in Rust: `no_std`, and builds for WebAssembly. |

## The reference implementation

```rust
use cronch_protocol::{Call, Envelope, Goal, Payload};

let goal = Goal {
    spec_lang: "lean4@4.35.0".into(),
    spec: "∀ (a b : Nat), a + b = b + a".into(),
    context: Default::default(),
};
let nonce = random_bytes::<16>();             // from a secure source
let request = Envelope::new(nonce.to_vec(), Payload::Call(Call::Solve(goal)));
let bytes = request.encode();                 // canonical CBOR
let request_hash = request.request_hash();    // what the response will name
let received = Envelope::decode(&bytes)?;     // refuses anything the spec doesn't allow
```

Its CBOR layer (`src/cbor/`) is **verified with [Verus](https://github.com/verus-lang/verus)**.
It is proved that:

- **the decoder is total:** on any input it returns, without panicking or overflowing;
- **it accepts only canonical encodings:** whatever it accepts is a well-formed value, and the
  input is exactly that value's one encoding (`theorem_canonical`);
- **it round-trips:** it accepts the encoding of every well-formed value, and gives back that
  value, so the encoding is injective (`theorem_round_trip`, `theorem_injective`);
- **the encoder writes exactly that encoding.**

Together, these are what let a content hash name an object rather than one way of writing it.
The typed layer on top (objects, messages, hashes) is tested against the vectors and fuzzed. It
isn't verified yet.

```sh
cd rust
cargo test                                        # unit tests, vectors, and the CDDL
cargo build --target wasm32-unknown-unknown       # the WebAssembly build
PATH="$(../scripts/install-verus.sh):$PATH" cargo verus verify   # the proofs (Linux x86-64)
```

Verus is needed only to check the proofs: the crate builds with any stable Rust from 1.88.

## Licences

The specification (`spec/`) is under [CC BY 4.0](LICENSE-SPEC). Everything else, the code and
the vectors included, is under [Apache 2.0](LICENSE).

## Status

A draft of version 1's core. The standard extensions (`signed/v1`, `reuse/v1`, `deadline/v1`,
`budget/v1`, `jobs/v1`, `execution/v1`) are next, each in its own spec.
