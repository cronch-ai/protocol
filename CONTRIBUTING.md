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
- **One interface for specs and programs.** A spec is a goal and an answer is a construction,
  named by its content hash, whether it is a proof, a pure program or an effectful program (a pure
  program is the effects goal with no uses, `spec/languages/effects.md`). A change that touches
  goals or constructions shows a vector for each kind it affects, and gives no kind a path the
  others don't have.
- **Cut** jargon the reader has to look up, hedging ("should", "probably", "in most cases"),
  restating the diff, background the reader already has, and every paragraph an example could
  replace.

Before you open a PR, check:

1. Can the reader see the change in one vector, with its bytes and outcome, in under a minute?
2. Does each claim in the body point at a vector, a proof, a test or a line?
3. Could an independent team implement the change from the spec diff and the vectors alone?
4. Is there a paragraph you could delete without losing anything the vectors and proofs don't
   already show? Delete it.

Pull requests merge by rebase-merge, always: each commit lands on `main` as it is, with no merge
commit. So a branch holds no merge commits either. To catch up with `main`, rebase onto it
(`git rebase origin/main`, or `git rebase --onto origin/main <old base>` for a branch stacked on one
that merged) and push with `--force-with-lease`. Never merge `main` into a branch: GitHub then
refuses to rebase-merge it.

## Expand or contract

A fix restores what the spec already says. Every other change does one of two things, and a PR
does only one:

- **Expand**: the protocol says or does something it didn't (languages as data, carrying objects
  across releases). A design doc settles it first, then the spec diff, its vectors, then the code.
- **Contract**: the crate does the same with less, by moving code onto one shared abstraction.
  Every vector keeps its bytes and its outcome (`git diff vectors/` is empty), every proof still
  verifies, and every old public name (Rust or JS) maps to one new name. If the abstraction is
  new, a design doc names it first.

A change that must alter bytes, a hash or an outcome is not a contraction: it's an expansion with
its migration step. A speed-up is a contraction too: titled `refactor:`, the same outputs, plus the
timing on `main` and on the branch. A change that both adds and tightens is two PRs, contraction
first, so the feature lands on the shared abstraction.

Each kind of PR has its own template in `.github/PULL_REQUEST_TEMPLATE/`, and asks for different
evidence:

| Kind | Title | It shows | It doesn't |
| --- | --- | --- | --- |
| Design doc | `docs: ...` | whether it expands or contracts, the example worked by hand or in a small checked model, the decisions made, and each open question with a recommendation | change the spec, vectors or code |
| Feature | `feat: ...` | expands: the spec diff, the vector with its bytes and outcome, and the proof or test for each property claimed | redesign: a design change goes in a docs PR first |
| Refactor | `refactor: ...` | contracts: the shared abstraction and every place moved onto it, a table of old name to new name, `git diff vectors/` empty, and `cargo verus verify` passing | change the spec, a vector's bytes or outcome, or a hash |
| Fix | `fix: ...` | the smallest input that fails on `main` (a vector or a test), the root cause in one line, and the same check passing | change the spec beyond the fix, or refactor |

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

## Discover, don't invent

Cronch is found more than it is made up. Most of what a change needs is already implied by
`spec/core.md`: goals, constructions, links, nodes. A design's job is to make that obvious.

- **Say it in the spec's terms first.** A new term, message or object kind earns a place only when
  that fails, and the PR shows where it fails.
- **Give what the spec implies its final shape.** When the spec implies a shape nothing uses yet,
  write that shape, not a stand-in to replace later.
- **Two names for one thing is a smell.** Keep one.

Examples:

- A pure program is not a new kind of goal. It is the effects goal with `uses: []`
  (`spec/languages/effects.md`), so status, the fold and checking take it as they take any other.
- Citing a construction by value is not a new object. It is one more link, `["value", c, g]`, next
  to `["goal", g]` (`spec/languages/lean4.md`).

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

## Types first

From Edwin Brady's *Type-Driven Development with Idris*: the type is the plan, and the program is
found by refining it. Here the types are the spec's CDDL, the crate's Rust types and the
reference node's TypeScript types, and the vectors are the cases each one must answer.

**Type, define, refine.** A change is written shape first. In the spec: the CDDL shape, then one
MUST per branch of it, then a vector per branch. In code: the signature, then the `match` (or
`switch`) with one arm per variant, then each arm's body. `todo!()` panics, so a hole never
merges into the crate ("No panics on any input"); a hole that waits is a design doc or an open
question, not code. "Specify first" under "Verified code" is the same rule for Verus.

**One shape per case.** The CDDL gives each case its own choice, holding only that case's
fields, rather than one map with optional fields that are present "when" another field says so.
The decoder then has one branch per choice, and a vector per branch.

```cddl
; Bad: "reason" is set only when "found" is false.
result = { "found": bool, ? "object": object, ? "reason": reason }

; Good (core.cddl).
result = object / not-found / failure / extension-result
```

**A checked fact is a value of its own type.** A Rust newtype with a private field, built only
by the function that checks it, carries the check with it: code that holds the value never
checks again.

```rust
pub struct JobId(Vec<u8>);

impl JobId {
    // The only way to build one: 16 to 64 bytes, or nothing.
    pub fn new(bytes: Vec<u8>) -> Option<JobId> { ... }
}
```

**Every function answers every input, and stops.** "No panics on any input" is the first half.
For the second, recursion and loops go down a measure the input gives (a length, a nesting
depth): Verus checks it with `decreases` (`src/cbor/decode.rs`), and outside verified code
reviews check it. In TypeScript, a `switch` over a union ends with an exhaustiveness check, so a
new variant fails to compile until every switch handles it.

```ts
function describe(answer: Answer): string {
  switch (answer.status) {
    case 200: return "answered";
    case 202: return "accepted, answer later";
    case 400: return "refused";
    default: return answer satisfies never;
  }
}
```

## Terms

Use the spec's terms: node, goal, construction, definition, hole, envelope, call, response,
content hash, header, extension, namespace. A change that adds or renames a term updates the
spec.

Of two names, take the one that says more plainly what the thing is or does. Translators,
checkers and archives are built from kept sources: `built`, never `made`.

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

## Design: cohesive modules, SOLID functions

### Cohesion: a type's methods share its fields

Lack of cohesion of methods ([LCOM](https://blog.ndepend.com/lack-of-cohesion-methods/)) measures
how much a type's methods share its fields:

```
LCOM = 1 - sum(MF) / (M * F)

M     = the type's public methods
F     = its fields
MF(f) = how many of the M methods read or write field f
```

0 means every method uses every field. Toward 1, the methods split into groups that share
nothing, and each group is a type of its own.

```rust
// Bad: M = 3, F = 3, MF = 1 + 1 + 2 = 4, LCOM = 1 - 4/9 = 0.56.
pub struct Job { id: String, plan: Vec<String>, log: Vec<String> }

impl Job {
    pub fn command(&self) -> String { format!("{}: {}", self.id, self.plan.join(" && ")) } // id, plan
    pub fn append(&mut self, line: String) { self.log.push(line) }                          // log
    pub fn last(&self) -> Option<&String> { self.log.last() }                               // log
}

// Good: Job { id, plan } with `command` (LCOM = 1 - 2/2 = 0), and
// JobLog { lines } with `append` and `last` (LCOM = 1 - 2/2 = 0).
```

You don't compute it on every PR. Write each method's fields next to it: if the methods fall into
groups that share no field, split the type; a function that reads none of a type's fields is a
free function in the module whose type it does read.

### SOLID, for modules and functions

- **S: one reason to change.** Decoding bytes and judging what they mean change for different
  reasons: `Header::decode` turns bytes into a `Header`, and policy (`signed::is_required`) takes
  the decoded `Envelope`.
- **O: new cases without edits.** A feature that a node can ignore is an extension in its own spec
  and module, named in `required` when a node must understand it, so adding one edits no core
  decoder. Inside the crate, an `enum` matched without `_` is right: a new variant makes the
  compiler list every place to change.
- **L: every implementation keeps the same promises.** The crate and `vectors/check.py` are two
  implementations of one spec, and the vectors are the contract test: each runs every vector and
  gets the same outcome.
- **I: take only what you use.** `signed_bytes(envelope, key, audience)` takes the key and
  audience, not a whole `Signed`. A function that reads one field of a message takes that field.
- **D: depend on the spec, not on a peer.** The crate takes bytes and returns values, with no
  I/O inside it: no socket, clock or store. What the caller knows comes in as a value
  (`Deadline::from_millis` takes a timeout, not a clock), so the same function runs in
  WebAssembly, a test and a node.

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
- **No indices**, in docs, specs or READMEs: no table of contents, no list of links to other
  files. Readers find things by search.

`cargo fmt`, `cargo clippy`, `cargo verus verify`, `vectors/check.py` and
`scripts/check-spec-cddl.py` check what they can, in CI. Reviews check the rest against this file.
