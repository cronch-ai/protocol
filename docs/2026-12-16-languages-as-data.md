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

> A language is its definition document plus everything its statements may name **without a link**.
> Both are hashed. A release of a tool is a checker or a translator, never part of a language.

Everything else a statement uses is already a link to an object. Only the unlinked names differ per
language:

| Language | Named without a link                                                                          | Today, by                        |
| -------- | --------------------------------------------------------------------------------------------- | -------------------------------- |
| lean4    | the 57 built-ins Lean's kernel knows by name (`Nat`, `Nat.gcd`, `String`, `Quot`, ...)        | a table in `lean4.md`'s appendix |
| verus    | `vstd`, the standard library a Verus release ships                                            | the release's name               |
| rocq     | `Corelib`, `Ltac2` and the plugins a release ships (`Stdlib` is already linked, file by file) | the release's name               |
| dafny    | the standard library a Dafny release ships                                                    | the release's name               |

So one field answers all four: `prelude`, a link to what statements name without a link.

```
D = h'...lean4.md bytes...'                       raw bytes, bafkrei...
T = {"Nat": ["def", 42(N)], "Nat.gcd": ["def", 42(G)], ...}    the 57 built-ins
L = {"type": "language", "name": "lean4", "rules": 42(D), "prelude": 42(T)}

V = h'...vstd sources of the release, as one archive...'
{"type": "language", "name": "verus", "rules": 42(D_verus), "prelude": 42(V)}
```

`rules` becomes a link to the document's bytes, so a changed document is a new language, as the core
spec already says ("Changing them makes a new language"). Every language has the same shape. A
language with nothing unlinked links an empty prelude.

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
built-ins, builds `T` and `L` from them, writes both with the objects, and prints `L`'s hash as
`language`. Linked summaries carry their language, and a mismatch is refused. A prototype that picks
among today's two languages this way (no version argument) gives:

| Export                          | Language printed                                 | Time               |
| ------------------------------- | ------------------------------------------------ | ------------------ |
| `Init.Prelude`, Lean 4.35.0     | version 1's (`bafyreifjj46c...`)                 | 0.3 s              |
| `Init.Prelude`, Lean 4.37.0-rc1 | version 2's (`bafyreiabvyah...`)                 | 0.3 s              |
| `Init.Prelude`, Lean 4.37.0     | version 2's                                      | 0.3 s              |
| all of `Init`, Lean 4.37.0      | version 2's, the same 90,794 objects as with `2` | 49.4 s, was 43.8 s |

An export that declares none of the 57 has no table of its own and must link a summary. The fill's
first piece of `lean` is the built-ins, exported by name as above.

## Languages as data

No implementation keeps a list of languages. A language is three objects anyone can publish: a
document, a prelude and the language object linking them. The translate tool derives Lean's from an
export. A Verus or Rocq checker derives its own from the release it was built from (hash its shipped
libraries). A node checks a goal in language `L` with whichever checkers its reader trusts for `L`,
keyed by `L`'s hash. This is the same move as checkers named by hash: the platform stops listing
what exists and reads it from objects.

## Specs and programs

| Kind              | Goal                                        | Changes                                       |
| ----------------- | ------------------------------------------- | --------------------------------------------- |
| Proof             | links its language; new hash                | language link only                            |
| Pure program      | Verus goal, links verus's new language      | language link only                            |
| Effectful program | `effects` goal, links effects' new language | language link only; effects' prelude is empty |

## Cutover

Every language's hash changes, so every goal, definition and construction's hash changes. Stored
objects are re-encoded once, as for protocol PR 104: Lean core's objects from fills, and the
registry's goals and constructions. Mathlib has files but no objects yet, so it costs nothing.
Order: protocol (core `language` shape, `lean4.md` without Section 2's release table and with its
tables moved to `prelude` objects, verus/rocq/dafny/effects preludes, translate tool, vectors, JS),
then one platform PR (languages by hash everywhere, `lean_versions()` and `spec_lang` strings gone,
re-encode job).

## Decisions

- Nolan, 2026-12-14 (signed-off spec): a goal names its language by the hash of its definition; a
  new release of a language's tools is a new checker.
- Nolan, 2026-12-16: languages by hash, never `lean4@N` or a release; all languages, not just Lean;
  formalize lean4 vs verus vs rocq, Lean 4.x.y vs 4.a.b, how each is hashed, languages as data.

## Open questions

1. **Is a library a release ships part of the language?** A Verus goal stating `s.len()` means
   whatever that `vstd` says. **Yes: `vstd`, `Corelib`/`Ltac2` and Dafny's library are the prelude,
   so a Verus release that changes `vstd` makes a new language, and one that only changes Z3 or Rust
   is a new checker.** Old goals stay checkable by the releases that make their language, and carry
   over by a bridge (fuzzy goals).
2. **Is the whole document in the hash?** Then fixing a typo in `lean4.md` is a new language. **Yes:
   notes and examples move out of the four language documents into `docs/`, so what's left changes
   only when validity does.**
3. **Cut over now?** **Yes, before Mathlib's objects exist: one re-encode of core and the
   registry.**
