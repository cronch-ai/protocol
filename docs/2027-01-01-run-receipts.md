# Run receipts for any program

A node runs programs all day: it builds a module, reads a compiled file, translates, checks. The
core can sign only the last of these, as a check run (`spec/core.md`, Section 4.5). This doc
proposes one signed object for every one of them, the **run receipt**: "key K ran program P on
inputs I and got output O". It says what happened, not that O is right. Whoever reads it decides
whether to rely on it, as for a check run today. The word is RISC Zero's: a receipt there is a
result and a seal, and here the seal is a signature.

It expands the protocol: a new object in `spec/core.md` and `spec/core.cddl`, in place of
`check_run`, and its signing in `spec/signed-v1.md`, Section 10.

## The shape

```cddl
run-receipt = { "type": "run_receipt", run, "signed": bstr }
run-step    = { "type": "run_step", run }

run = (
  "program": link,              ; the object that is the program, as a check run's `checker`
  "inputs": { * tstr => any },  ; named inputs; an object is a link
  "output": any,                ; what the program gave, links included
  "steps": [* link],            ; run-steps it took to get there, in order
)
```

- **One MUST, as for check runs.** A signer MUST NOT sign a receipt whose `output` the program did
  not give. A run that ends without output (stopped, out of time) has no receipt. An error the
  program reports is an output.
- **Signed once for a long run.** A `run_step` has no signature. Its content hash is covered by
  the receipt that links it, at any depth, so one signature covers every step. A node MUST NOT
  rely on a step except through an inclusion proof (`spec/inclusion-v1.md`, Section 3) whose root
  is a receipt whose signatures verify.
- **Run once.** The **run key** is the SHA-256 of the encoding of `{"program": P, "inputs": I}`.
  It is the same for every signer and computed before the run, so a node stores outputs under it
  and looks there before it runs anything.
- **Signing** is `check-run-signed` (`spec/signed-v1.md`, Section 10) with the prefix
  `cronch/run-receipt/v1` and a zero byte.

## One example

The node with key N builds `Init.Core` with Lean 4.38's elaborator P, from the sources S, against
the outputs of the two modules it imports, then translates and checks. Each step is a `run_step`,
and N signs once:

```
; the build of one module
B = {"type": "run_step",
     "program": 42(h'00017112204f1c…e2'),          ; P, Lean 4.38's elaborator (a tool, role elaborator)
     "inputs": {"module": "Init.Core",
                "sources": 42(h'0001711220a93b…07'),  ; S, as a tool's `built_from` links it
                "imports": [42(h'00017112201d7e…5a'),  ; output of the step that built Init.Prelude
                            42(h'0001711220c4a0…91')]}, ; and Init.SizeOf
     "output": 42(h'00017112206e52…b3'),           ; O, the elaborator's output for Init.Core
     "steps": []}

; the check, which today is a check run
K = {"type": "run_step",
     "program": 42(h'0001711220e7d9…4c'),          ; Lean 4.38's kernel, a checker
     "inputs": {"construction": 42(h'…C'), "goal": 42(h'…G')},
     "output": "passed",
     "steps": []}

; the whole run, signed once
{"type": "run_receipt",
 "program": 42(h'0001711220b210…6d'),              ; the node's build driver
 "inputs": {"module": "Init.Core", "sources": 42(h'0001711220a93b…07')},
 "output": 42(h'…C'),
 "steps": [42(h'…B'), 42(h'…T'), 42(h'…K')],       ; build, translate (T), check
 "signed": <<{"key": {"Ed25519": h'3b6a27bc…'},
              "signature": {"Ed25519": h'9f12d0e4…'}}>>}
```

A node that trusts N for P and wants `Init.Core` computes the run key of B's `program` and
`inputs`, asks for it, and gets B, with `[receipt]` as its inclusion proof, and O. It builds
nothing. A node that doesn't trust N runs P itself: same run key, and its own O either matches or
shows that one of the two signers is wrong.

## How check runs fit

A check run is a run receipt whose program is a checker:

| `check_run` (core 4.5) | `run_receipt` |
| --- | --- |
| `checker: K` | `program: K` |
| `construction: C`, `goal: G` | `inputs: {"construction": C, "goal": G}` |
| `verdict: "passed"` | `output: "passed"` |
| `signed` | `signed`, same shape, new prefix |

Two objects for one statement is the smell CONTRIBUTING names, so `check_run` goes and "check
receipt" is the name for this case. Section 6.3's rule becomes "check it, or count a receipt whose
program is a checker it trusts for the goal's language, with these inputs and output `passed`".
The field name `verdict` goes with it. `reuse/v1`'s lookup of check runs (Section 4) becomes a
lookup by run key.

**Core, not an extension.** It replaces a core object. And it must be fetchable, which only a
core object is: `object` in `core.cddl` is a closed choice, and Section 8 discards a message that
doesn't match it.

**Not `execution/v1`'s receipt.** That one records an effect in the world (Section 4): running it
again repeats the effect, it is keyed by an idempotency key, and it is not an object. A run
receipt is for a run that any node can repeat and compare, so it is keyed by what went in. Same
word, different thing; each spec says which it means.

## Prior art

- **SLSA provenance**: builder, build definition with resolved dependencies, and subject. Here
  signer and `program`, `inputs`, and `output`.
- **Nix and Bazel**: an output is stored under the hash of the builder and its inputs (a store
  path, an action key). That is the run key.
- **in-toto Statement**: subjects by digest, a predicate, a signed envelope. Here every part is a
  link, so the statement is an object and inclusion/v1 works on it.

## Specs and programs

| Kind | Goal | Construction | What checks it |
| --- | --- | --- | --- |
| proof | unchanged | unchanged | its checker; the check's receipt replaces the check run |
| pure program | unchanged | unchanged | same, and running it gets a run receipt |
| effectful program | unchanged | unchanged | same; a run stays `effects/v1`'s outcome |

## Decisions

- Nolan, 2027-01-01: every program application the node makes is signed.
- Nolan, 2027-01-01: the name is "receipt", and the doc says plainly that a receipt records what
  happened, not that the output is correct. A check receipt is a run receipt whose program is a
  checker.

## Open questions

1. **Inputs named, or a list?** A list is shorter; names say which input is the goal.
   **Recommendation: named, as above.**
2. **Old check runs.** Every check run's content hash changes. **Recommendation: nodes read
   `check_run` for one release and sign only run receipts; a node re-signs what it still relies on.**
3. **A flat run of thousands of steps** makes one huge `steps` list. **Recommendation: no new tree
   object; the driver groups steps under steps of its own (one per module), so each list stays
   small.**
4. **`effects/v1`'s outcome of a pure program** says the same as a run receipt. **Recommendation:
   keep the outcome for runs under a grant; a runner of a program with `uses: []` also signs a run
   receipt, and the outcome links it, in a later doc.**
5. **Which object holds a file** (sources, an elaborator's output)? The example needs only that they
   are links, as a tool's `built_from` already does. **Recommendation: a separate doc.**
