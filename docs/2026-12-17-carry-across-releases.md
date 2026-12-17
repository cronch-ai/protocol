# Carrying work across languages

A release that changes a prelude makes a new language (core Section 4.1). Every goal and
construction links its language, so nothing kept in the old one answers a goal in the new one. This
doc adds three rules to core, for every family: how an object is **carried** into another language
of its family, where it **means the same** there, and which changes a move **starts from**. Lean is
the example below; nothing in the rules names a built-in, a kernel or a tool.

## The rules

A form refers to another object by a link, or by a name its language's prelude gives (core Section
7.1). Carrying keeps every link and fixes every name:

```
carry(o, L') =
  o                                      if o is in no language (a prelude's own objects)
  o with language := L',                 otherwise, where
       each link x     := carry(x, L')
       each name n     := n                    if L'.prelude gives n what o's prelude gave it
                          a link to that       otherwise: the old meaning, as an ordinary link
                          object, as the family's spec writes one
```

- **Carry** is a function of objects alone: every node gets the same carried hash. It searches for
  nothing. A carried construction is checked by the checkers a reader trusts for `L'`, like any
  other.
- **Same in.** `o` means in `L'` what it meant in `L` exactly when `L'`'s prelude gives every name
  `o` reaches, through its links, what `L`'s gave. That needs only the two preludes: a set of
  languages, not a range, known the moment a release's language is.
- **First change.** Between two versions of a library, an object whose content the new one lacks
  while it has every object it links. A statement that moved, moved because it reaches one. Each
  gets one bridge, an ordinary goal `old -> new` in `L'` (fuzzy goals, platform
  `docs/2026-12-15-fuzzy-goals.md`).

The one family-specific piece is how a name becomes a link: the family's spec says it, as it
already says what a name means.

| Family  | A name the prelude gives                         | Carried, when the new prelude differs                          |
| ------- | ------------------------------------------------ | -------------------------------------------------------------- |
| lean4   | a literal's built-ins (`"hi"` names `String.ofList`) | the application it unfolds to: `String.ofList [Char.ofNat 104, Char.ofNat 105]` |
| verus   | a `vstd` item                                    | a link to the old `vstd` item (once `vstd` items are objects)   |
| rocq    | a `Corelib` item                                 | a link to the old item (once `Corelib` items are objects)       |
| effects | none: the prelude is empty                       | nothing to do: every carried object means the same             |

Note: in lean4 a built-in is already referenced by a link that the table gives (`["def", G]`), and
`G` is in the base language, so it carries as it is: a carried object keeps linking 4.35.0's
`Nat.gcd`, now an ordinary definition. Only a literal names its built-ins by the table, so only a
literal is rewritten.

## One example

Lean 4.35.0 makes language A; 4.37.0 makes B, whose prelude gives `Nat.gcd`, `Nat.land`,
`Nat.lor`, `Nat.xor`, `String`, `String.ofList`, `String.ofByteArray`, `String.rec` and `autoParam`
other definitions.

```
A goal, 4.35.0:  {"type": "goal", "language": 42(A),
                  "spec": {"type": "lean4/expr", ... ["const", ["def", 42(gcd_A)], []] ...}}
carried into B:  {"type": "goal", "language": 42(B),
                  "spec": {"type": "lean4/expr", ... ["const", ["def", 42(gcd_A)], []] ...}}
B's own goal:    {"type": "goal", "language": 42(B),
                  "spec": {"type": "lean4/expr", ... ["const", ["def", 42(gcd_B)], []] ...}}
```

The carried goal is true in B, about 4.35.0's `gcd`, and closed by the carried proof once a checker
for B passes it. B's own goal is a different object; the bridge `gcd_A = gcd_B` closes it from the
carried one.

**Re-check, measured.** Everything `Mathlib.Data.Nat.Prime.Basic` needs at Mathlib `v4.35.0`
(84,183 theorems, 78,716 definitions, Lean core included), carried, is **accepted by 4.37.0's kernel
in 189 s**: the export with A's changed built-ins renamed, so B's kernel can't take them for its own,
and its 12,743 string literals unfolded. All of 4.35.0's `Init`: accepted in 105 s. `autoParam`
keeps its name in that export: translation strips it from constructor types, the one place a
kernel reads it.

**Same in, and B's own, measured.** By content fingerprints that link by content, never by name,
as hashes do:

| Theorems of A (4.35.0) | Count  | Same in B (`same_in`) | Carried statement is B's own (4.37.0) |
| ---------------------- | ------ | --------------------- | ------------------------------------- |
| Lean's `Init`          | 45,494 | 75.0%                 | 66.2%                                 |
| Lean's `Std`           | 34,383 | 32.2%                 | 28.3%                                 |
| Lean's `Lean`          | 9,483  | 19.0%                 | 17.3%                                 |
| Batteries              | 1,625  | 86.2%                 | 81.3%                                 |
| Mathlib slice          | 13,535 | 93.5%                 | 67.9%                                 |

The slice is the Mathlib theorems that `Order.Basic`, `Algebra.Group.Basic`, `Algebra.Ring.Basic`,
`Data.Nat.Prime.Basic` and `Data.Int.GCD` import, at tags `v4.35.0` and `v4.37.0`. The two columns
differ because a release also changes ordinary definitions, which is the same move as a new library
revision.

**First changes, measured.**

| Theorems that moved | Count  | First changes behind them | All among the 5 most common | Among the 10 most common |
| ------------------- | ------ | ------------------------- | --------------------------- | ------------------------ |
| `Init`              | 15,359 | 341                       | 81%                         | 86%                      |
| `Std`               | 24,659 | 183                       | 16%                         | 78%                      |
| Mathlib slice       | 4,340  | 1,113                     | 20%                         | 38%                      |

`Init`'s most common: `List.utf8Encode` (6,699, `String`), `Nat.bitwise`'s termination proof
(5,895), `WellFounded.fixF` (3,182, now `Classical.choice` of the unique solution instead of
`Acc.rec`) and `Nat.gcd`'s termination proof (1,090). `fixF`'s bridge is four lines and one level
up is a rewrite, both checked on 4.35.0 and 4.37.0 in
[Bridge.lean](2026-12-17-carry-across-releases/Bridge.lean):

```lean
theorem fixF_bridge : @fixF_A.{u, v} = @WellFounded.fixF.{u, v} := by
  funext α r C F x a
  induction a with
  | intro x h ih => rw [WellFounded.fixF_eq]; exact congrArg (F x) (funext fun y => funext fun p => ih y p)
```

The model, `carry`, `same_in` and `changed_entries` with the fold closing B's goals from carried
work, is `carry.gleam` in platform's `docs/2026-12-14-cronch-model` (5 tests, `gleam test` there).
To measure again, with each release's toolchain on `PATH` (`lake env` first, in a Mathlib checkout
at the release's tag, for the Mathlib rows):

```sh
lean --run docs/2026-12-17-carry-across-releases/Fingerprint.lean old.tsv Init Std Lean   # 4.35.0
lean --run docs/2026-12-17-carry-across-releases/Fingerprint.lean new.tsv Init Std Lean   # 4.37.0
python3 docs/2026-12-17-carry-across-releases/report.py old.tsv new.tsv Init
leanexport Mathlib.Data.Nat.Prime.Basic > a.ndjson                                         # 4.35.0
python3 docs/2026-12-17-carry-across-releases/carry_export.py a.ndjson b.ndjson Nat.gcd Nat.land Nat.lor Nat.xor String
lean --run tools/lean4/Check.lean b.ndjson                                                 # 4.37.0: accepted
```

## What changes

| Where                    | Change                                                                                      |
| ------------------------ | ------------------------------------------------------------------------------------------- |
| `spec/core.md`           | Section 4.1: carrying, same-in, first change, as above, with "carried" in Section 1.3        |
| `spec/languages/*.md`    | each family: how a name its prelude gives becomes a link (the table above)                  |
| Rust and JS              | `carry(object, language)`, `same_in`, `first_changes`; the lean4 literal rule in its module |
| vectors                  | a goal and proof carried from A to B, with their hashes; a literal unfolded                 |

The platform part (carry and re-check on each new language, the "Runs on" view, bridges posted as
goals) is platform PR 640.

## Specs and programs

| Kind              | Goal                                     | Carried construction                    | What checks it                   |
| ----------------- | ---------------------------------------- | --------------------------------------- | -------------------------------- |
| Proof             | `gcd_comm` in A, carried into B          | its proof, carried                      | B's checkers the reader trusts   |
| Pure program      | a Verus goal; `vstd` is its prelude      | the program, carried; same in where the `vstd` items it reaches are unchanged | the new release's checker |
| Effectful program | an `effects` goal; the prelude is empty  | the program, carried; same in every `effects` language | the reader's `effects` checkers |

## Decisions

- Nolan, 2026-12-17: wants an MSRV-like view of which releases can run the code we have, and the
  adjacent move: objects that avoid the changed built-ins re-translate and re-check with no search,
  an upgrade-cost estimate, bridges old to new in the fuzzy-goal sense.

## Open questions

- **Is a carried copy linked to what it was carried from?** Carry is a function, so anyone can
  recompute it. **No link: a node that wants the provenance recomputes `carry`.**
- **What if a re-check fails?** A built-in a kernel computes with (`Nat.gcd` on big numbers) is a
  plain definition in a carried copy, so a proof that leaned on that can time out, and two releases'
  kernels can disagree (`EtaPartial`). Neither happened above. **A failed check run like any other.**
