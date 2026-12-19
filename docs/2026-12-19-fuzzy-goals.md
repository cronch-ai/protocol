# Fuzzy goals

Draft. This records the suggestions agreed so far. The problem statement is being worked out with
Nolan and will be rewritten from it, and so may everything below it.

A goal never changes: it is named by its hash. An intent does change. "FLT", "Mathlib", "the reward
for this search" mean something before anyone writes the exact object, and the exact object gets
fixed, weakened, rewritten and moved to new languages. A **fuzzy goal** is that intent as an object
of its own: a name that stays while its **head**, the object that stands for it now, changes.

This would be an extension, not core: a node that ignores fuzzy goals still checks every goal and
construction correctly (core Section 1.4, goal 6). Nothing in it is a permission. Anyone may
publish anything, and each reader decides what it counts, as it already does for check runs (core
Section 4.5).

## One example

The fuzzy goal `sq`, "squares of positives are positive", from
[platform `docs/2026-12-15-fuzzy-goals.md`](https://github.com/cronch-ai/platform/blob/main/docs/2026-12-15-fuzzy-goals.md).
Its library changes `Pos`, so its exact statement moves from `sq_A` to `sq_C`.

```
F  = {"type": "fuzzy_goal", "intent": "squares of positives are positive",
      "suggests": <count restatements signed by Nolan's key>}
R1 = {"type": "restatement", "previous": 42(F),  "head": 42(sq_A), "signed": <<Nolan>>}
R2 = {"type": "restatement", "previous": 42(R1), "head": 42(sq_C), "signed": <<Nolan>>}
R2' = {"type": "restatement", "previous": 42(R1), "head": 42(sq_weak), "signed": <<Eve>>}
```

- The name of `sq` is `F`'s hash. Every ID stays a content hash.
- `R2` and `R2'` share `previous`: a fork. Nothing stops Eve publishing `R2'`. A reader who takes
  `F`'s suggestion counts `R2` and reads `sq` as `sq_C`. A reader who counts Eve reads `sq_weak`.
  Neither is wrong on the protocol's terms; each reader's head is the newest restatement in the
  chain it counts.
- Proofs of `sq_A` carry to `sq_C` through one hole, the bridge goal `sq_A -> sq_C`:

| Bridge                         | Carried construction `bridge proof_A`     |
| ------------------------------ | ----------------------------------------- |
| none needed: the hash is equal | closed                                    |
| a construction is checked      | closed                                    |
| nobody has written one         | open, like a `sorry`: the hole is the gap |

So "start over" is not a separate case. A rewrite with no bridge leaves the hole open, and the
reader's fold already shows that.

## Three uses

| Use              | Head                          | Who publishes restatements             | What a reader might count                                             |
| ---------------- | ----------------------------- | -------------------------------------- | --------------------------------------------------------------------- |
| A library        | a revision, not a single goal | an importer following upstream         | restatements signed by that importer                                  |
| A general intent | a goal                        | its author; anyone who disagrees forks | the author's key                                                      |
| An RSI reward    | a goal, the current reward    | a person or a program                  | only restatements whose bridge is closed, so the target only tightens |

A Git repo is one convenient way to track a fuzzy goal: an importer reads each commit and publishes
a restatement. The repo is never the name.

## Specs and programs

The head is a link to any object, so a proof, a pure program and an effectful program move the
same way: one restatement, one bridge hole, one carried construction. The platform doc's table
of the three kinds applies unchanged.

## Decisions

- A fuzzy goal is a formal object, in an extension, not in core (Nolan, 2026-12-19).
- Use cases include libraries, general intents and reward signals for RSI. A Git repo is only a
  convenient tracker (Nolan, 2026-12-19).
- A restatement is any change to how an intent is formalized, not only a fix for gaming (Nolan,
  2026-12-19).
- No bridge is a `sorry` (Nolan, 2026-12-19).
- "Can move" is a suspect idea in a decentralized network. Here no rule says who may move a
  fuzzy goal. Readers count restatements (proposed 2026-12-19, written down at Nolan's ask; not yet
  settled).

This replaces the platform doc's restatement `(owner, label, new head, previous)`: the name is a
hash instead of `(owner, label)`, and the owner becomes the first object's suggestion.

## Open questions

- **What problem does this solve, exactly?** Spec elicitation, next. **Start from the problem and
  work back.**
- **Does a restatement name its fuzzy goal, or only `previous`?** Only `previous` keeps one source
  of truth; naming `F` makes them easy to find. **Only `previous`, with lookup left to an
  extension call.**
- **Where does a restatement's signature come from?** A `signed` field shaped like a check run's
  reuses signed/v1's keys without building on its envelopes. **Optional `signed` field, as on check
  runs.**
- **What form does a suggested policy take?** **Wait for the elicitation.**
- **How is the bridge goal stated?** `A -> B` needs an implication the language may not have, and a
  library head isn't one goal. **Each family says how, as it does for negation.**
- **How does a reader learn of the newest restatement?** Hashes can't name "the latest", so any
  node can hide one. **Leave out of the first version; a log could come later.**
