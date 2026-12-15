# Cronch federation protocol

[![DOI](https://zenodo.org/badge/github/1474763676.svg)](https://doi.org/10.5281/zenodo.24881862)

Ask anyone for a proof, and check the answer yourself.

The Cronch federation protocol lets one party, a **node**, ask another for work toward a **goal**: a
statement to prove or a program to construct, in a language such as Lean, Rocq or Verus. Nodes may
be language models, theorem provers, solvers, people, or whole platforms. The answer comes back as a
**construction**, which may leave smaller obligations open as **holes** for others to fill. Nothing
is taken on the sender's word: the receiver checks every result with a checker of its own choosing.

## What you get

- **Results you don't have to trust.** Any node can answer, because no answer is accepted until
  your own checker accepts it.
- **Work that is never repeated.** Every goal and construction is named by a hash of its content,
  so a proof made once can be found, fetched, and reused by anyone, and new work builds on old.
- **Big problems, shared out.** A construction can leave holes, so a goal splits into smaller ones
  that different nodes solve, and the pieces fit back together by hash.
- **A small core that grows.** The core is two calls, `solve` and `fetch`, over canonical CBOR.
  Budgets, deadlines, signatures, and reuse are optional extensions that a node can ignore
  without breaking anything.

```mermaid
flowchart LR
  requester[Requester] -->|"solve(goal)"| responder["Responder<br/>(model, prover, person, platform)"]
  responder -->|"construction, with holes"| requester
  responder -.->|"solve(hole)"| other[Other nodes]
  requester -->|"fetch(hash)"| any[Any node]
  requester --> checker["Your own checker<br/>(Lean, Rocq, Verus)"]
  checker -->|accepted| result[Checked result]
```

## What's here

The specification, starting at `spec/core.md`, is the protocol, and an independent team can
implement it from that alone. Language-neutral test vectors in `vectors/` are the conformance
suite. The reference implementation is a `no_std` Rust library, parts of it formally verified
with [Verus](https://github.com/verus-lang/verus), and it also ships as a WebAssembly package for
JavaScript. `cronch-lean4-translate` translates a Lean export into objects, linking to the
objects of the libraries it uses, and `cronch-compose` composes each (construction, goal) pair into
what its goal's language checks, so a checker can compose where it runs; each release ships both
built for x86-64 Linux.

```sh
cd rust
cargo test --all-features
python3 ../vectors/check.py
PATH="$(../scripts/install-verus.sh):$PATH" cargo verus verify -p cronch-protocol
```

## License

The specification (`spec/`) is licensed under [CC BY 4.0](LICENSE-SPEC). Everything else,
including the code and the test vectors, is licensed under the [Apache License 2.0](LICENSE).
