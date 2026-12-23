# Types keep their names in their IDs

Today the lean4 language names every declaration by its shape alone. So two types with the same
shape, like `LT` and `LE`, get one ID. This doc asks whether they should, and recommends that a
type's ID include its Lean name, while definitions and theorems stay shape-only.

## What happens today

`docs/2026-12-23-types-keep-their-names/Merge.lean` and `Opaque.lean`, translated by the protocol
0.16.12 translator under Lean 4.35.0 (`run.sh` in the same folder prints the CIDs; last 6
characters shown):

| Theorem | Statement | Goal |
| --- | --- | --- |
| `lt_is_le` | `@LT = @LE` | `5gn36m` |
| `lt_is_lt` | `@LT = @LT`, proved by `rfl` | `5gn36m` |
| `add_is_mul` | `@HAdd = @HMul` | `7j5uly` |
| `point_is_pair` | `Point = Pair` (two structures of two `Nat`s) | `honzo4` |
| `point_comm` | `p.x + p.y = p.y + p.x` for `p : Point` | `ffciya` |
| `pair_comm` | `p.a + p.b = p.b + p.a` for `p : Pair` | `ffciya` |
| `a_is_b` | `secretA = secretB` (two `opaque`s of type `Nat`) | `hphpta` |
| `a_is_a` | `secretA = secretA`, proved by `rfl` | `hphpta` |
| `two_lt_three` | `2 < 3` | `aujgae` |
| `two_le_three` | `2 ≤ 3` | `mactwu` |

`class LT α where lt : α → α → Prop` and `class LE α where le : α → α → Prop` are the same shape,
so they are one object. `2 < 3` and `2 ≤ 3` still differ, because the instances inside them
differ (`Nat.lt` and `Nat.le`).

## Why it matters

**1. It changes what "proved" means.** `lt_is_le` and `lt_is_lt` are one goal, so the `rfl` proof
of `@LT = @LT` closes `@LT = @LE` too. Lean can't prove `@LT = @LE`: Lean tells types apart by
name. The same holds for `Point = Pair` and `secretA = secretB`. So a node can show
"`@LT = @LE`: closed" for a statement no Lean user can prove.

This never proves something Lean disproves. A world where `LT` and `LE` are literally one class
is a valid Lean world, so Lean can't refute anything true there. But it is a stronger theory
than Lean's, and Cronch would be the only place it holds.

Definitions are different. `def one := 1` and `def uno := 1` also share an ID, but Lean proves
`one = uno` by `rfl` itself, since it unfolds both. So sharing an ID for definitions changes
nothing Lean can prove.

**What Lean's own documents say.**

- The Lean Language Reference, [The Type System](https://lean-lang.org/doc/reference/latest/The-Type-System/):
  "Constructors, type constructors, recursors, and opaque constants are not subject to
  substitution, while defined constants may be replaced with their definitions." Its list of
  reductions has δ as "Replacing occurrences of defined constants by the definition's value", and
  nothing that equates two different constants.
- The same reference, [Inductive Types](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/):
  "New inductive types extend Lean's core logic—they are not encoded or represented by some other
  already-present data."
- Mario Carneiro, [The Type Theory of Lean](https://github.com/digama0/lean-type-theory/releases/download/v1.0/main.pdf)
  (2019). Section 2.5: a constant is definitionally equal only to itself (at equal levels), and δ
  is added "for definitions" only. Section 2.7.2: "in Lean you can write exactly the same
  inductive definition twice and get two possibly distinct (but isomorphic) types", and the
  theory leaves "equality of types in a universe almost completely unspecified, so that most of
  these statements are left undecided."

So in Lean, `LT` and `LE` are two constants that never unfold into each other, and `@LT = @LE`
is one of the type equalities Lean leaves undecided. Cronch's shape-only IDs decide it as true.

**2. It makes answers slow to use.** `by cronch` checks an answer inside the user's file. The
file has `LT` and `LE`; the answer has one ID for both. The checker can't tell which one the
answer means, so it adds a copy of that ID and re-checks every lemma that mentions it. For a
`grind` answer that is 229 lemmas: 12 s to re-check, against 0.3 s to just rerun `grind`
(cronch-ai/tactic PR 3). Any answer from a node hits the same wall.

## Options

| | Matches Lean's "proved" | Answers map back to the file | Same-shape types share goals | Changes IDs |
| --- | --- | --- | --- | --- |
| A. Types, constructors and opaques carry their Lean name | yes | yes | no | yes |
| B. Every declaration carries its name | yes | yes | no, nor definitions | yes |
| C. Keep IDs; map back by how each ID is used | no | mostly | yes | no |
| D. Keep IDs; cache re-checks | no | no | yes | no |

- **A.** An `inductive` block's kernel form adds each type's and constructor's full Lean name,
  and an `opaque` or `axiom` its name. These are exactly the declarations Lean tells apart by
  name. Definitions and theorems stay shape-only: renaming a lemma or a `def` changes no ID.
- **B.** Like A, plus definitions. More IDs change on every rename, and Lean doesn't need it
  (point 1).
- **C.** The checker guesses, from `LT.lt`'s argument, which of `LT` and `LE` an ID stands for.
  No protocol change. But it guesses wrong where a lemma is about the class itself (`@LT = @LE`
  has nothing to go by), and point 1 stays.
- **D.** Makes the second re-check fast, not the first, and point 1 stays.

## Recommendation: A

It is the only cheap option that makes Cronch's "proved" equal Lean's, and it removes the cause
of the 12 s, not just the symptom. The core model doesn't change: an ID is still the hash of an
object's content. What changes is what the lean4 language counts as a type's content, and in Lean
a type's name is part of what it is.

What it costs:

- **Every ID that mentions a type changes**, including `Nat` and the built-ins. That is nearly
  every goal. It needs a protocol release and re-translation, through the existing
  carry-across-releases and migrate-on-touch paths.
- **Same-shape types stop sharing goals.** `point_comm` and `pair_comm` become two goals. Lean
  agrees they are two theorems, so nothing true is lost, only a merge Lean wouldn't make.
- **Renaming a type changes the IDs of everything that mentions it.** Lean breaks every
  downstream file on such a rename too. Renaming a lemma or a `def`, which is far more common,
  still changes nothing.

Expected after A, to be measured when built: `LT` and `LE` get two IDs, each answer ID maps to one
name in the file, and the 229 lemmas are found as the file's own instead of copied.

## What the spec change touches

- `spec/languages/lean4.md` Section 4.4: `lean4/inductive` gets a `name` per type and per
  constructor, `lean4/opaque` and `lean4/axiom` a `name`. Recursors are named from their type, as
  Lean's kernel derives them.
- Section 5: the rule "Two entries may have the same reference" then applies only to definitions
  (`outParam` and `semiOutParam`). `LT.lt` and `LE.le` get different references.
- Section 6.2: composition names those declarations by their own name instead of their CID.
- Identity (Section 8) needs no change: it already keys a type by its CID.

## Open questions

- Should a type's name be its full Lean name (`Mathlib.Foo.Point`), or the last part only?
  **Full name: that is what Lean compares.**
- Should constructors carry their own names, or is the type's name enough to make IDs differ?
  **Their own: it lets an answer's constructors map back to the file's by name too.**
