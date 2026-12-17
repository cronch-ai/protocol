# Languages as data

A language is named by the hash of its definition (platform `docs/2026-12-14-cronch.md`). Today only
part of that holds:

| Language | `rules` today                                                     | What the hash covers           |
| -------- | ----------------------------------------------------------------- | ------------------------------ |
| lean4    | `"lean4, version 2, as specified by spec/languages/lean4.md"`     | a sentence with a number in it |
| verus    | `"verus, as specified by spec/languages/verus.md"`                | a sentence                     |
| rocq     | `"rocq, as specified by spec/languages/rocq.md"`                  | a sentence                     |
| effects  | `"effects, version 1, as specified by spec/languages/effects.md"` | a sentence with a number in it |

The definition itself, the document and the tables, is not in the hash. Editing `lean4.md` changes
what a goal means without changing its hash. And Lean (and effects) carry a number; Lean also
carries a list of Lean releases in `lean4.md` Section 2, which the translate tool, the JS API
(`lean4LanguageHash(2)`) and the platform (`lean_versions()`, `lean4@1`) all repeat.

## The rule

> A language is a **family**, defined once, plus a **prelude**: everything its statements may name
> **without a link**. Both are objects, linked by hash. A release of a tool is a checker or a
> translator, never part of a language.

```
F = {"type": "language-family", "name": "lean4",
     "forms": "<CDDL of lean4/expr, lean4/inductive, ...>"}        written once, by hand
T = {"Nat": ["def", 42(N)], "Nat.gcd": ["def", 42(G)], ...}       the 57 built-ins
L = {"type": "language", "family": 42(F), "prelude": 42(T)}
{"type": "goal", "language": 42(L), "spec": ...}
```

A family is a name and its forms: data, no program and no prose.

- **Agreeing on a family is linking the same hash.** `F1` and `F2` with the same name but different
  `forms` are two families, as two git commits are two trees. The name is display only (core 4.1).
  This repo's vectors publish the hash of each family it defines; anyone may mint another, and
  readers choose which to trust.
- **A version is a family plus its prelude.** Lean 4.35.0 and 4.37.0 are two `L`s under one `F`,
  differing only in `T`.
- **Composition is checker code.** A construction is checked on its own, with the goals it cites
  assumed, and the fold over check runs closes the rest. No step needs one composed term:

  ```
  t : T   cites goal g    checker K checks t assuming g   -> run (t, T, K, passed)
  c : g                   checker K checks c              -> run (c, g, K, passed)
  fold: T closed, because g closed                        -> no composed term anywhere
  ```

  Building a lean4export file from objects is what Lean's checker does to feed its kernel. It is
  named by the checker's hash and trusted as the checker is. `lean4.md` Section 6 moves to the Lean
  checker's spec.

- **Negation is a core combinator,** like all-of and any-of:
  `{"type": "goal", "language": 42(NOT), "spec": [42(G)]}`. A construction for it is checked by the
  checkers the reader trusts for `G`'s language: Lean's kernel checks a term of type
  `¬(∀ n, odd n → prime n)`, and `9 = 3 * 3` refutes "every odd n is prime". A language whose
  checkers don't check `NOT` has no refutations (Verus today).
- **Acceptance is the checkers the reader trusts for `L`.** Every program in the system is a
  checker, whose provenance is the existing "built from kept sources" question. None is part of a
  language's identity.
- **`spec/languages/*.md` documents a family**; it is not hashed.

Everything else a statement uses is already a link to an object. Only the prelude differs in kind
per family:

| Family  | Prelude: named without a link                                                                 | Today, by                        |
| ------- | --------------------------------------------------------------------------------------------- | -------------------------------- |
| lean4   | the 57 built-ins Lean's kernel knows by name (`Nat`, `Nat.gcd`, `String`, `Quot`, ...)        | a table in `lean4.md`'s appendix |
| verus   | `vstd`, the standard library a Verus release ships                                            | the release's name               |
| rocq    | `Corelib`, `Ltac2` and the plugins a release ships (`Stdlib` is already linked, file by file) | the release's name               |
| dafny   | the standard library a Dafny release ships                                                    | the release's name               |
| effects | nothing: an empty prelude                                                                     | `version 1` in its rules         |

## Lean 4.x.y vs 4.a.b

Two Lean releases share a language exactly when their built-ins translate to the same table. The
release is not asked. The table is computed from the export itself:

| Release    | Built-ins vs table A (from 4.35.0)                                                                                   | Language |
| ---------- | -------------------------------------------------------------------------------------------------------------------- | -------- |
| 4.35.0     | all 57 same                                                                                                          | A        |
| 4.36.0-rc2 | all 57 same (2026-12-13 check)                                                                                       | A        |
| 4.37.0-rc1 | 8 differ: `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `String`, `String.ofList`, `String.ofByteArray`, `String.rec` | B        |
| 4.37.0     | the same 8 differ; all 57 equal 4.37.0-rc1's                                                                         | B        |

Measured 2026-12-16 with `leanexport Empty -- <57 names>` from each release's zip and
`examples/lean4_builtins.rs`. B's eight differ because their Lean definitions changed between
releases (for example `Nat.gcd`'s), so a goal mentioning `Nat.gcd` really is a different object.

A Lean kernel at release R is a checker of the language its own built-ins make. Two releases with
one table whose kernels disagree, such as the partly applied constructor's eta (`EtaPartial`), are
two checkers of one language that disagree. The reader's trust decides between them, as for any
checker. `tools/lean4/check_release.py` stops deciding versions and becomes a disagreement report.

## The translate tool

`cronch-lean4-translate <export> <out> [<summary> ...]` takes no version. It translates the export's
built-ins, builds `T` and `L` from them (with lean4's `F`, which the tool carries), writes `T`, `L`
and `F` with the objects, and prints `L`'s hash as `language`. Linked summaries carry their
language, and a mismatch is refused. A prototype that picks among today's two languages this way (no
version argument) gives:

| Export                          | Language printed                                 | Time               |
| ------------------------------- | ------------------------------------------------ | ------------------ |
| `Init.Prelude`, Lean 4.35.0     | version 1's (`bafyreifjj46c...`)                 | 0.3 s              |
| `Init.Prelude`, Lean 4.37.0-rc1 | version 2's (`bafyreiabvyah...`)                 | 0.3 s              |
| `Init.Prelude`, Lean 4.37.0     | version 2's                                      | 0.3 s              |
| all of `Init`, Lean 4.37.0      | version 2's, the same 90,794 objects as with `2` | 49.4 s, was 43.8 s |

An export that declares none of the 57 has no table of its own and must link a summary. The fill's
first piece of `lean` is the built-ins, exported by name as above.

## Languages as data

No implementation keeps a list of languages. A family is minted once by whoever defines it; a
language is a family plus a prelude, two objects anyone can publish. The translate tool derives
Lean's from an export. A Verus or Rocq checker derives its own from the release it was built from
(hash its shipped libraries). A node checks a goal in language `L` with whichever checkers its
reader trusts for `L`, keyed by `L`'s hash. This is the same move as checkers named by hash: the
platform stops listing what exists and reads it from objects.

## Tools link to languages

A language is fixed when it is minted and tools keep arriving, so links run from a tool to a
language, never back. Runs and outputs already link them:

```
goal    = {"type": "goal", "language": 42(L), ...}
run     = {"type": "check_run", "goal": 42(G), "checker": 42(P), "verdict": "passed", ...}
summary = {"language": "bafy...L", "objects": ..., "refs": ...}        the translate tool's output
```

To find the tools for `L` before any run exists, the node that built a tool signs one object (signed
as a check run is, core 4.5):

```
{"type": "tool", "role": "checker", "language": 42(L), "program": 42(P), "built_from": 42(S)}
```

| `role`     | `program` does                                        | Lean example                         |
| ---------- | ----------------------------------------------------- | ------------------------------------ |
| checker    | decides a construction against a goal in `L`          | Lean's kernel at 4.37.0, plus export |
| translator | turns a tool's output (an export) into objects in `L` | `cronch-lean4-translate`             |
| elaborator | turns source text into what the translator reads      | `lean` at 4.37.0                     |

- **An entry is not trust.** A reader still chooses `P` for `L`; a false entry yields failed runs or
  objects that link another `L`, which any node sees.
- **`built_from`** is the CID of the kept sources `P` was built from, so anyone can rebuild `P` and
  compare hashes.
- **One tool, several languages** is several entries. Lean's kernel at 4.36.0-rc2 checks `L_A`; if a
  future release's kernel accepts two tables, it gets two entries.
- The platform keeps these today in a private table (library-manager's built tools). The cutover
  publishes them as `tool` objects, one per release it follows.

## Each release, automatically

A new release needs no person:

| Family             | Step on a new tag                                           | Same language as before when            |
| ------------------ | ----------------------------------------------------------- | --------------------------------------- |
| lean4              | export the 57 built-ins, translate them: `T`, then `L`      | `T` is unchanged (4.36.0-rc2 vs 4.35.0) |
| verus, rocq, dafny | hash the libraries the release ships: the prelude, then `L` | the libraries are unchanged             |

The release's kernel or verifier is then built as a checker for that `L`, from kept sources, as the
platform does today, and published as a `tool` object. The platform already follows Lean's and
Verus's tags (`follow-releases`); this adds the `L` step. A person is needed only for a new form (a
new family) or a new name Lean's kernel recognizes (the tool's list of built-ins grows).

## Specs and programs

| Kind              | Goal                                        | Changes                                       |
| ----------------- | ------------------------------------------- | --------------------------------------------- |
| Proof             | links its language; new hash                | language link only                            |
| Pure program      | Verus goal, links verus's new language      | language link only                            |
| Effectful program | `effects` goal, links effects' new language | language link only; effects' prelude is empty |

## Cutover

Every language's hash changes, so every goal, definition and construction that links to it may
change. A reencode supplies the old-to-new object hashes and the new language objects; the protocol
rewrites links in unsigned objects. It refuses to guess a replacement for an old language or
rewrite a signature. A signed check run whose goal or construction changes remains under its old
hash as historical evidence; a checker must run again and issue a new signature for the new pair.
Order: protocol (core `language`, `language-family` and `tool` shapes, `NOT` beside all-of and
any-of, Section 7 without composition and negation, `lean4.md` without Section 2's release table and
with its tables moved to `prelude` objects, verus/rocq/dafny/effects preludes, translate tool,
vectors, JS), then one platform PR (languages by hash everywhere, `lean_versions()` and `spec_lang`
strings gone, re-encode job).

## Re-encoding

The protocol's `migrate` takes a complete mapping of old object hashes to new hashes, plus the
new language object for each old language hash. The caller builds and checks this mapping while
re-encoding the object graph. The protocol validates the target language object and applies the
mapping to object links; it cannot establish that the caller chose a semantically equivalent
language.

The old language object contains only a display name and prose rules. It does not contain the new
family forms or prelude, and it may describe a custom language. No migration can infer those
objects. The caller must supply them or migration fails.

A check-run signature covers its construction, goal and checker hashes. When one changes, the
signature cannot be transferred: the old check run is retained only as historical evidence and
the checker must run again. A signed tool whose language, program or source hash changes likewise
needs a new signature. The protocol refuses to rewrite either signed object.

## Decisions

- Nolan, 2026-12-14 (signed-off spec): a goal names its language by the hash of its definition; a
  new release of a language's tools is a new checker.
- Nolan, 2026-12-16: languages by hash, never `lean4@N` or a release; all languages, not just Lean;
  formalize lean4 vs verus vs rocq, Lean 4.x.y vs 4.a.b, how each is hashed, languages as data;
  define a language family once by name, reference versions by hash plus built-ins; no prose in the
  hash; compute each release's language automatically.
- Nolan, 2026-12-16 21:57Z: yes to open questions 1 and 3 below.
- Nolan, 2026-12-16 22:18Z (review threads): a family is `{name, forms}`; composition is checker
  code and negation the core `NOT` combinator, so no program pulled from a repo is in a language's
  identity.
- Nolan, 2026-12-16 23:04Z: tools link to languages by a signed `tool` object, designed in this PR.

## Open questions

1. **Is a library a release ships part of the language?** A Verus goal stating `s.len()` means
   whatever that `vstd` says. **Yes: `vstd`, `Corelib`/`Ltac2` and Dafny's library are the prelude,
   so a Verus release that changes `vstd` makes a new language, and one that only changes Z3 or Rust
   is a new checker.** Old goals stay checkable by the releases that make their language, and carry
   over by a bridge (fuzzy goals).
2. **What does a family hold besides its name?** **Only `forms`. Composition is checker code and
   negation is the core `NOT` combinator (Nolan, convinced 22:18Z, review threads on this PR).**
3. **Cut over now?** **Yes, before Mathlib's objects exist: one re-encode of core and the
   registry.**
