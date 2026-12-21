# Conformance lives in protocol

The platform vendors this repo's `vectors/` (`test/fixtures/protocol-vectors/`, 6.6 MB, copied
whole on every pin) and reads them from 12 test files. That's a smell: a vector checks protocol
logic, and protocol logic should only exist here. If the platform needs a vector, either it still
has its own copy of protocol logic, or it is borrowing protocol's data as a test input.

This doc **expands** the protocol with two things and lets the platform **contract** to zero vector
reads:

- **a conformance suite**, shipped in the npm package, that you point at any node's URL. It
  checks what only a whole node can get wrong: what it answers over the wire;
- **the names of the Lean built-ins**, so a node computes each release's language from its own Lean,
  and the platform stops generating and carrying its own copy of them from the vectors.

Everything else the platform reads vectors for is already tested here, through the same functions.

## What the platform reads today, and where each goes

Checked at platform `60d0943` (pinned to 0.16.4) and protocol `0bf82c8`.

| Platform test | Vectors | What platform-side code it really checks | Already tested in protocol | Move |
| --- | --- | --- | --- | --- |
| `conformance_test`: platform's CBOR codec | `cbor.json` | `domain/cbor`, a second CBOR codec | `js/test/cbor.test.ts` | Gone: `domain/cbor` is being deleted by the tactics contract PR (in flight). |
| `conformance_test`: protocol's CBOR codec | `cbor.json` | `cbor_ffi.mjs`, Gleam value ⇄ npm `CborValue` | same | Delete. The adapter keeps a few hand-written round trips, one per value case. |
| `conformance_test`: objects held and encoded back | `objects.json` | `linked_ffi.mjs`, JS object ⇄ Gleam ADT | `vectors.test.ts` "objects.json" | Delete. Platform's own service tests already round-trip every object it makes. |
| `conformance_test`: signed check runs | `signed-v1-check-runs.json` | nothing: `linked.verify_check_run` is a one-line FFI call | `extensions.test.ts` | Delete. |
| `conformance_test`: lean4 family and languages | `lean4.json` | `domain/lean4_builtins.gleam` (6,630 generated lines: each release's language object and built-ins summary) | `vectors.test.ts` "lean4.json" | **New export** of the built-in names (below). Platform computes each language from its own Lean, and deletes the generated module and its generator. |
| `conformance_test`: translations, kernel composition | `lean4.json` | the same carried summaries and languages; the calls are protocol's | `vectors.test.ts` "lean4.json" | Delete with the row above. |
| `conformance_test`: source goal identity | `lean4-identity.json` | the same carried summary | `vectors.test.ts` "lean4-identity.json" | Delete with the row above. |
| `domain/lean4_test`, `test/cronch/protocol/lean4_builtins` | `lean4/builtins*.ndjson`, `identity-gt.ndjson` | that the generated module matches the built-ins | same | Delete with the row above. |
| `protocol_message_test` | `messages.json` | `envelopeToJs`/`envelopeFromJs` in `linked_ffi.mjs` | `vectors.test.ts` "messages.json" | Delete. Every envelope the node sends or reads goes through the adapter, so the **suite** checks it over the wire. |
| federation gateway `log_test`, `local_test` | `exchange-v1-log.json` | the gateway as a bounty-log host: its RPC, storage and order | `exchange.test.ts` "a host that appends the example's calls writes the example's log" | The log's bytes are `appendEntry`'s. Hosting is node behaviour, so it moves to the **suite's** `exchange/v1` section. A platform unit test keeps its own two calls, with no vector. |
| 6 service tests (checker, registrar, close-holes, objects, goal status) | `lean4/holes.ndjson` | nothing protocol: it's a convenient Lean library with holes | n/a | Not conformance. Platform keeps its own copy, with its `.lean` source, under `test/fixtures/lean/`. A Lean export is Lean's format, not protocol's. |
| `scripts/pin-protocol.sh`, `ascii.gleam`, `biome.json`, `.gitattributes` | the whole directory | the copy itself | n/a | Stop copying; drop the exclusions. |

Not a vector read: `protocol.json`'s `adds` lists vector file names from the release's
`migrations/` step files. The pin's rollback guard reads the names, never the vectors. It stays.

## The suite

`cronch-protocol/conformance`, compiled into the package the way `cronch-protocol/node` is, and a
bin:

```sh
npx cronch-conformance http://127.0.0.1:8787/ --key <node key text>
```

It is a requester (`node.ts`'s `call`) plus a list of checks. Each check sends real bytes to the
URL and holds the answer to `spec/core.md` and `spec/http.md`. It needs nothing from the node but
its URL and key. (Once nodes serve `/.well-known/cronch`, the key comes from there, and checking
the descriptor becomes a check of its own.)

One check, worked through:

```
H0 = hash of {"type":"goal", ...} that the suite makes fresh, so no node holds it

suite -> node   POST /   signed/v1 envelope, call {type: "fetch", hash: H0}, request hash R
node  -> suite  200      envelope E

pass iff  verifyEnvelope(E) under the node's key        (signed by the node)
     and  E answers R                                    (answers this call)
     and  E's outcome is failure "not_found"             (the only right answer for H0)
```

A node that answers `not_found` unsigned fails with
`fetch of an unknown hash: the response isn't signed by the node's key`.

The first set is the core and `signed/v1`, the things `node/test/node.test.ts` already checks
against node B, rewritten to take a URL:

- `fetch` of an unknown hash: `not_found`, signed, answering the call;
- an extension call it doesn't implement: `unsupported`, naming the namespace;
- a call requiring an extension it doesn't implement: `unsupported`;
- an unsigned call: answered, signed by the node's key, with no audience;
- `http.md`'s table, for each invalid vector of `messages.json` sent as a body, a message that
  isn't a call, another content type, and a body past 16 MiB;
- `solve`: if the node answers with a construction, a `fetch` of its hash gives back the same
  bytes. A node that answers `unsolved` passes; the suite doesn't know what a node can solve.

Vectors stay here: the suite reads `messages.json` from the package itself, so a node's CI never
sees the file.

Later sections, one PR each, picked by the extensions the node says it implements: `deadline`,
`budget`, `jobs/v1`, then `exchange/v1`'s log host. Over the wire the suite can't set the node's
clock, so the log check is not "the example's bytes". Instead the suite posts the example's calls
in order, reads the log, and checks that `readLog` accepts it and that its entries are those
calls in that order. `appendEntry`'s bytes are already tested here.

**Who runs it:**

- **protocol CI** runs it against the reference node (`serve` on 127.0.0.1), and against a
  deliberately broken node (unsigned answers, wrong request hash, an object for a hash it doesn't hold).
  A suite that passes a broken node is a bug, so each broken node must fail exactly the check
  aimed at it.
- **platform CI** runs it in `mise run integration`, which already runs the services under
  wrangler dev, against the federation gateway's `POST /`. It installs nothing new: the suite is
  in the pinned package.

## Each node computes its Lean languages

Decided (Nolan, 2026-12-21): the package ships **no list of Lean releases**. A list in the package
reads as "the Lean releases Cronch supports", and there is no such list: any release has a
language, computed from its own built-ins (`lean4.md`, Section 2). So each node computes the
language of each release it checks with, from that release's own Lean.

What protocol adds is spec data, not release data:

```ts
lean4BuiltinNames(): string[]   // Appendix A, in table order: "Nat", "Nat.zero", ..., "String.rec"
```

A node exports those names with the release's `lean4export` and translates the export alone:

```
names  = lean4BuiltinNames()                       // 57 names
export = leanexport Empty -- names...              // run by the release's own Lean
t      = lean4Translate(export, {})                // no summary: the export declares every built-in
language = the object of t.objects whose hash is t.language
summary  = t.refs                                  // what lean4Translate takes to translate a library
```

It is tested in `vectors.test.ts`: for each export of the built-ins in `vectors/lean4/`, the names
of its language's table are `lean4BuiltinNames()`, in order.

The platform does it at runtime: lean-checker, which already holds each release's Lean, exports
the built-ins the first time a release is used; the Worker translates them, keeps the language as
an object and the summary alongside it. `domain/lean4.gleam` keeps only which releases it checks
with, and their languages become computed, not constants.

This is the `lean4` language binding, not the core model: the core still knows only languages by
hash.

## Order

Expand before contract, one PR at a time:

1. protocol, feat: the suite (core + `signed/v1`), run here against the reference node and the
   broken ones. Release.
2. platform, feat: `mise run integration` runs the suite against the federation gateway.
3. protocol, feat: `lean4BuiltinNames()`, tested against the built-ins' exports. Release.
4. platform, feat: compute each release's language and summary at runtime, from lean-checker's
   export of the built-ins.
5. platform, refactor: pin the release; delete `domain/lean4_builtins.gleam`, its generator, and
   the conformance, message, check-run and Lean-built-ins tests. Move `holes.ndjson` to the
   platform's own fixtures. Waits on the tactics contract that deletes `domain/cbor`.
6. platform, refactor: the log tests drop the vector; `pin-protocol.sh` stops copying
   `vectors/`; delete `test/fixtures/protocol-vectors/`.
7. protocol, feat, one each: the suite's `deadline`, `budget`, `jobs/v1` and `exchange/v1`
   sections, each also run by the platform once it implements that extension.

After 6, `grep -r vectors` in the platform finds nothing but `protocol.json`'s step metadata.

## Open questions

1. **Does a table of Lean releases belong in the package?** Decided no (Nolan, 2026-12-21): it
   would read as the releases Cronch supports. The package gives the built-in names, and each node
   computes its languages from its own Lean (above), at runtime in the platform.
2. **What covers `linked_ffi.mjs`'s object mirror** once `objects.json` leaves? Recommend: the
   platform's own service tests, which round-trip every kind of object it makes, plus the suite for
   envelopes. The mirror itself is the remaining leak (Gleam ADTs that copy protocol's object
   types). Shrinking it is the package-split work, not this doc.
3. **Should the suite's key come from the descriptor from day one?** Recommend no: pass `--key`
   now. The reference node doesn't serve `/.well-known/cronch` yet. Add the descriptor check when
   it does.
