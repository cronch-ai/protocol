# Contributing

The rules for every change to this repository, by people and agents alike.

## Commit Messages

All commits must be a single line following [Conventional Commits](https://www.conventionalcommits.org/), as concise as possible. Examples:

- `feat: implement Foo`
- `fix(feature): undo mistake`

## Pull Requests: "convince me that this is correct"

Every PR has to convince its reader that it is correct, and prose doesn't. Show it instead.

- **Show the bytes.** A rule change comes with the vector that shows it: its bytes and its
  outcome (accepted, rejected with which error, or which hash). The PR body quotes that vector,
  with the bytes in CBOR diagnostic notation, and both `tests/vectors.rs` and `vectors/check.py`
  check it.
- **Prove, don't argue.** A property claimed for the crate is a Verus contract or lemma, named in
  the PR. Where a proof isn't practical, it's a test in `tests/api.rs`. A claim with neither is a
  guess: label it, or cut it.
- **Spec text that maps to code.** A rule is one MUST, with a CDDL shape the reader can match to
  one decoder branch. If tying the spec to the code needs a paragraph, rewrite the rule.
- **Cut** jargon the reader has to look up, hedging ("should", "probably", "in most cases"),
  restating the diff, background the reader already has, and every paragraph an example could
  replace.

Before you open a PR, check:

1. Can the reader see the change in one vector, with its bytes and outcome, in under a minute?
2. Does each claim in the body point at a vector, a proof, a test or a line?
3. Could an independent team implement the change from the spec diff and the vectors alone?
4. Is there a paragraph you could delete without losing anything the vectors and proofs don't
   already show? Delete it.

## Design

`spec/core.md` is the protocol, and `spec/core.cddl` the shape of its messages. Start there. The
design and its rationale are in the Linear documents "Cronch federation protocol: from proofs to
effectful programs" and "Cronch platform architecture on the federation protocol"; where they
differ from the spec, the spec holds.

Everything that acts is a node (`spec/core.md`, Section 1.4, goal 7): solvers, checkers,
executors, runners and hosted agents are all addressed by key and reached by the same calls. A
change that gives one kind of party a path the others don't have, or that depends on where a peer
runs, needs a strong reason.

This repository is the open standard. The Cronch platform (`cronch-ai/platform`) is one
implementation of it, and gets no special treatment: nothing here may depend on it, name its
services, or assume its deployment. A test for any change: could an independent team implement
it from the spec alone?

## The spec decides

The spec is normative, and the code conforms to it, never the other way round.

- **A change to the protocol starts in the spec.** Change `spec/core.md` and `spec/core.cddl`
  first, then the vectors, then the code. A rule quoted in `core.md` must match `core.cddl`;
  `scripts/check-spec-cddl.py` checks this.
- **Every rule has a vector.** A MUST in the spec that bytes can show (something accepted,
  rejected, or hashed) has a vector in `vectors/`. The vectors are language-neutral and are the
  conformance suite, for this crate and any other implementation.
- **The vectors are the source of truth.** `examples/gen_vectors/` writes them, and both
  `tests/vectors.rs` (the crate) and `vectors/check.py` (an independent implementation of the
  spec, sharing no code with the crate) check them. A spec change updates `check.py` too. Regenerate them only when the spec
  changes, and review the diff: a hash that changes is a breaking change.
- **Minimal core.** A feature goes in the core only if a node that ignores it could not
  interoperate correctly. Otherwise it is an extension, in its own spec (`spec/<name>-v<N>.md`).
  A language definition (core Section 7) is in `spec/languages/<language>.md`, with its vectors
  in `vectors/<language>.json`. A transport is in `spec/transports/<transport>.md`, with its
  vectors in `vectors/<transport>.json`.

## Terms

Use the spec's terms: node, goal, construction, definition, hole, envelope, call, response,
content hash, header, extension, namespace. A change that adds or renames a term updates the
spec.

## Comments

Code is obvious and declarative: its names, types and structure say what it does, so it needs no
comments. A comment is written only when it is absolutely necessary, because the code cannot say
it itself.

- **The comments that earn a place** state a reason the reader could not guess, a fact from outside
  the code with a durable link (for example `https://www.rfc-editor.org/rfc/rfc8032#section-5.1.7`),
  or a limit of a tool. Each is one plain sentence, written once in the codebase.
- **Rules live in the API.** Where a type or a constructor can hold a rule, it holds it, so that
  correct use needs no instructions. `signed::sign` sets `required` itself, for example.
- **References are durable.** A comment points at stable URLs and names, never at the section
  numbers of `spec/`, which change as the spec does.
- **Discovery is by search.** A README or module doc says what its subject is, and leaves its
  parts to `ls`, `find` and `ag`.

## Rust

`rust/cronch-protocol` is the reference implementation: `no_std` with `alloc`, so that it
builds for WebAssembly, and with `unsafe_code` forbidden.

- **No panics on any input.** Decoding never indexes out of bounds, unwraps or overflows.
  Untrusted bytes become `Option` or `Result`.
- **Few dependencies.** Each one is in the trusted base of every implementation that uses this
  crate. Add one only when it is audited and there is no small way without it.
- **Plain cargo builds.** Verus is needed only to verify, never to build or use the crate.

## Verified code

`src/cbor/` is verified with Verus (pinned in `rust/verus-version`). Its invariants are the
theorems in `src/cbor/theorems.rs`, and `decode` and `encode` carry them in their contracts.

- **`cargo verus verify -p cronch-protocol` passes on every commit**, with no features and with
  `--features all`. CI runs both.
- **No `admit`, `assume` or `external_body` in verified code.** A proof that requires one is
  incomplete.
- **`cfg(verus_only)` only guards imports and attributes**, never code, as Verus's documentation
  warns: anything else can make a proof unsound.
- **Specify first.** A new verified function's spec says what the protocol requires, in the
  spec's terms, before its body exists. A spec weakened to fit the code is a red flag in review.
- **Trusted code lives in `src/trusted.rs`**, each function with the smallest specification the
  proofs need.
- **Prefer proofs to tests, and tests to nothing.** The object and message decoders are verified
  never to panic, objects to round-trip, envelopes to encode to their canonical value,
  decoded envelopes to encode back to their bytes, and distinct objects to have distinct headers
  unless SHA-256 has a collision. Headers are verified to round-trip, and the header of an
  object to hash to its content hash. `inclusion` proofs are verified to be accepted exactly when
  valid, to be built whenever a chain admits one, and to round-trip, and its message processing
  (`check`, `included`) to follow the extension's rules. `message::accept` is verified to
  discard exactly the responses the core says a requester discards. All of it is tested against
  the vectors and fuzzed in `tests/api.rs`.

## Keeping it clean

Code drifts when a change leaves the things around it behind. Each PR checks its own wake:

- **Delete, don't strand.** Code, vectors, tools and workflow steps that nothing uses any more go
  in the PR that stops using them.
- **Grep for what you renamed or removed.** A rename or deletion includes the comments, specs,
  READMEs and scripts that name the old thing: `git grep -n <old name>` comes back empty.
- **Comments say what's true now**: no history, no "to be renamed". History is in git.
- **Issues are GitHub issues.** Cite `#91` (or `cronch-ai/platform#342`), never a Linear id.
- **Standards are linked at the section.** An RFC is cited as a link to rfc-editor.org at the
  cited section, as in `https://www.rfc-editor.org/rfc/rfc8949#section-4.2.1`; other standards
  link to their official text. A spec cites them in its References section, IETF style.
- **No indexing on input outside verified code.** In a module Verus doesn't verify, data from
  bytes is read with `.get(..)` and `?`, not `[..]`, so "no panics on any input" holds by
  construction rather than by a reader's check.
- **Nothing generated is tracked**: no `__pycache__`, `target/`, `js/pkg/`. The vectors are the
  exception: they are generated, tracked, and reviewed as a diff.
- **READMEs are short.** What it is and what you get from it, one diagram, a couple of commands.
  Never an index of links.

`cargo fmt`, `cargo clippy`, `cargo verus verify`, `vectors/check.py` and
`scripts/check-spec-cddl.py` check what they can, in CI. Reviews check the rest against this file.
