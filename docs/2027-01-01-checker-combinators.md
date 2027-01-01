# Checkers made of checkers

Take one node's choice as the example: cronch.org accepts a Lean answer only if two things hold.
Lean's kernel takes the proof term at the goal's type, and the term rests on no axiom beyond the
three of the built-in table (`propext`, `Quot.sound`, `Classical.choice`), so not on `sorry`
(`spec/languages/lean4.md`, Section 7.2, conditions 1 and 2; Section 7.1, condition 4, for source
form). It runs these as two programs, a kernel K and an axioms check A, and needs to say "both must
pass". Another node may trust another set, and a caller may ask for another set for its own solve.
This doc settles how a set of checkers is named.

**No default per language.** The protocol names no checker, or set of checkers, as a language's
default, and this doc adds none. Which rule a node trusts for a language is that node's choice
(core Section 4.5), the same as which signers it trusts. "Default" below always means one node's
own setting.

## What it decides

The protocol already has the shape. `exchange/v1` names a bounty's checkers per language as

```cddl
rule = { "any": [+ link] } / { "all": [+ link] }
```

with the links in ascending bytewise order, so the same set is one value (`spec/exchange-v1.md`,
Section 3), and Section 11.1 defines what it accepts from the check runs of its parts. This doc
proposes that this be the one shape for a combination of checkers, wherever one is named. It
expands `spec/core.md` by one term, the **checker rule**, moved there from `exchange/v1`, and adds
no object, no message and no bytes.

Three other ways were weighed:

| Option | Why not |
| --- | --- |
| A new object kind, `{"type": "checker_all_of", "checkers": [...]}` | Its check run would repeat what the parts' check runs already say: two names for one thing. A node that counts N's check runs for K and for A already relies on C without running either (`spec/core.md`, Section 4.5, the note). |
| A program W that runs K and A | Works today, with no change. But W is a third checker with its own hash: it changes when K or A does, a node that trusts K and A must trust W too, and W's `failed` does not say which part refused. Allowed, as any checker is; not how a combination is named. |
| A goal `combinators/all_of` | It combines goals, not checkers. K and A check one construction against one goal G, and the checker is chosen by the node, not part of the goal (`spec/core.md`, Section 4.2). `all_of` also needs two distinct goals. |

## One example

A node N trusts, for the Lean language L, the rule (with A's link sorting before K's):

```
{"all": [A, K]}
```

A solver answers the goal G with the construction C. N runs each part and signs one check run
per part, as today (Section 4.5). The rule itself runs nothing and has no check run:

```
{"type": "check_run", "construction": C, "goal": G, "checker": A,
 "verdict": "passed", "signed": h'...'}
{"type": "check_run", "construction": C, "goal": G, "checker": K,
 "verdict": "passed", "signed": h'...'}
```

Here `A`, `C`, `G` and `K` stand for tag-42 links (`spec/core.md`, Section 3.2). N accepts C
against G because it counts a `passed` run of every part and a `failed` run of none, as
`exchange/v1` Section 11.1 defines "passes". Had C rested on `sorry`, A's run would say
`failed` and C would not be accepted under `all`; under `{"any": [A, K]}` it would be. The
vectors of `exchange/v1` already hold both outcomes (Section 11.4, Eve's answer to `H1`), so the
move changes no vector.

A node that finds this rule's runs elsewhere asks `reuse/v1:runs` once per part
(`spec/reuse-v1.md`, Section 4), as a bounty's parties already do.

## Proposed CDDL

In `spec/core.cddl`, taken from `exchange-v1.cddl` unchanged:

```cddl
; The checkers a node or a caller requires for one language, each a link to its program.
checker-rule = { "any": [+ link] } / { "all": [+ link] }
```

`exchange-v1.cddl`'s `rule` becomes a reference to `checker-rule`, so it keeps one name.

## Specs and programs

| Kind | Goal | Construction | What checks it |
| --- | --- | --- | --- |
| proof | a `lean4` goal | a `lean4` term | each checker of the rule, one check run each |
| pure program | the effects goal with `uses: []` | a program | the same |
| effectful program | an effects goal | a program | the same |

A rule reads no field of a goal's language, so it applies to every kind alike.

## Decisions

- Nolan, 2027-01-01: checkers may be combinators. On a host's Lean default, kernel and axioms
  must both pass.
- Nolan, 2027-01-01: the caller chooses the checkers for its own solve.

## Open questions

1. **Where does the rule live?** It is used only by `exchange/v1` today. **Recommendation: core
   Section 4.5, next to "counts", since a rule is which check runs a node counts for a language;
   `exchange/v1` and any later extension then cite it rather than each other.**
2. **A part that decides only one condition, such as A, is not a checker by `spec/core.md`
   Section 7**, which has a checker decide satisfaction. **Recommendation: reword Section 7 so a
   checker gives a verdict, and the rule a node trusts for a language decides satisfaction;
   `lean4.md` Section 7.2 then names K for condition 1 and an axioms check for condition 2.**
3. **Nesting (`all` of an `any`)?** The Lean case is flat. **Recommendation: flat until a case
   needs more; a nested branch can be added later without changing any rule already written.**
4. **A `not` of a checker?** **Recommendation: no. A `failed` verdict is already a value, and
   "passes unless K passes" trusts nothing.**
5. **How does a caller name its rule on a solve?** `solve` carries no checker (`spec/core.cddl`).
   A responder that ignores the rule still interoperates, since the requester checks what it gets
   (Section 7). **Recommendation: an extension carrying `{ + hash-text => checker-rule }` in
   solve's `ext`, the bounty's map shape, in a doc of its own.**
6. **The "check receipt" rename.** **Recommendation: land it first, so this doc's spec diff uses
   the new name once.**
