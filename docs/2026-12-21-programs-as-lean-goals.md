# Programs as Lean goals

A requester asks for a program that touches the world, such as "GET this URL once and give me the
response", and wants to get back something they can check rather than trust. Today
`spec/languages/effects.md` states such an ask as an **effects goal**, in a language of its own,
and a checker would have to translate that goal into a Lean goal before Lean could check anything.
That is two goals, two hashes and a translation for one verdict.

This doc removes the second path. **A program's goal is an ordinary `lean4` goal**, built from a
small library that `lean4.md` fixes. A check run names it the way it names any proof's goal. Effects
are defined per language family: each family that hosts programs gets its own library. **Effect
signatures** (what `get` means) stay one shared object with one hash, and requests and responses
cross the wire as plain data, so a runner never needs to know which language a program was written
in.

## One example

The HTTP getter: take a URL, GET it once, halt with the response. The requester's goal is this Lean
statement:

```lean
def http : String := "bafyreieghtdk525x4vpji545onkpjdusfmzgwq374xohjrt4wz7x743wom"

def getterRun (url : String) (r : Data) : List Event :=
  [.requested http "get" (getArgs url), .answered r, .halted r]

def Ensures (input : Data) (t : List Event) : Prop :=
  match input with
  | .text url => ∃ r, t <+: getterRun url r      -- a prefix of [GET url, answered r, halted r]
  | _         => ∃ x, t <+: [.halted x]

abbrev HttpGetter : Type 1 := Goal [(http, ["get"])] Ensures
```

`http` is the content hash of the `http` effect signature, the one `effects.md` Section 3 defines.
`Goal`, `Data`, `Event` and `Machine` are the library:

```lean
structure Machine where
  State  : Type
  start  : Data → State × Action
  resume : State → Data → State × Action

def Goal (uses : List (String × List String)) (property : Data → List Event → Prop) : Type 1 :=
  { m : Machine // ∀ input t, m.Trace input t → Allowed uses t ∧ property input t }
```

A request names its operation by the signature's hash plus a name, `request http "get" args`. So
`Allowed [(http, ["get"])] t` says every request in run `t` is `get` of that signature.

Translated to kernel form, `HttpGetter` is a plain `lean4` goal object. Checking constructions
against it:

| Construction                                       | Lean 4.35.0's kernel |
| -------------------------------------------------- | -------------------- |
| `⟨getter, getter_ok⟩`                              | accepted             |
| `⟨tracker, getter_ok⟩` (pings a tracker URL first) | rejected             |
| `tracker_fails`: no proof pairs with `tracker`     | accepted             |

The tracker only ever requests `http.get`, so comparing its requests with a grant would let it
through. Only the goal catches it.

To run the getter, a runner needs its next action. That is also a Lean goal, closed by `rfl`:

```lean
theorem getter_start :
    (getter.start (.text "https://example.com/")).2 =
      .request http "get" (.map [("uri", .text "https://example.com/"), ("fields", .array [])]) := rfl
```

A runner may compute the action any way it likes, but the action it takes must be the one that goal
names. All of the above compiles on Lean 4.35.0 with no `sorry`. It is #141's
`vectors/lean4/Effects.lean` with requests naming signatures by hash instead of by position.

## Specs and programs

| Kind              | Goal (a `lean4` goal)              | Construction          | Checked by    |
| ----------------- | ---------------------------------- | --------------------- | ------------- |
| proof             | `¬ ∀ input t, tracker.Trace … → …` | `tracker_fails`       | Lean's kernel |
| pure program      | `Goal [] EnsuresDouble`            | `⟨double, double_ok⟩` | Lean's kernel |
| effectful program | `Goal [(http, ["get"])] Ensures`   | `⟨getter, getter_ok⟩` | Lean's kernel |

There is one goal per row, one checker and one path. A pure program is a program goal with no uses.

## What changes

| Today (`effects.md`, #141)                                    | With this doc                                        |
| ------------------------------------------------------------- | ---------------------------------------------------- |
| goal `{type: effects/goal, host, uses, ensures}`              | a `lean4` goal `Goal uses Ensures`                   |
| a node derives the host goal from the effects goal            | nothing to derive                                    |
| core rule: a check run names the derived goal (`core.md` 4.5) | no rule: a check run names the goal                  |
| `ensures` is a fragment of Lean inside another language       | the whole goal is Lean in kernel form                |
| a request names its use by index, `request 0 "get"`           | by signature hash, `request http "get"`              |
| a runner reads `uses` from the effects goal                   | a runner reads `uses` from the goal's first argument |

A runner still checks a grant before it runs anything. The goal's head is `Goal` and its first
argument is a literal list of pairs, so reading it needs only the references of `Goal`,
`List.cons`, `List.nil` and `Prod.mk` in that language, and no Lean. A goal of any other shape is
not a program goal, and a runner refuses it.

## Vector size

This design doesn't fix the size by itself, and checking each construction alone wouldn't either.
In #141, the 8 effects compositions add 11.4 MB to `lean4.json`. Everything but their expected
kernel exports is 194 KB of that. Each export is 1.1 to 2.0 MB, because it carries the `String`,
`List` and `Nat` declarations that the library depends on, once per composition.

The fix is in the vector format, not the design: a composition gives the SHA-256 of its expected
export instead of the export's bytes, and an implementation compares hashes. That takes each effects
composition from 1.1 to 2.0 MB down to 21 to 31 KB. Done for every composition, `lean4.json` would be
about 1.4 MB, smaller than main's 3.0 MB, whose exports are most of its size too. When a hash
doesn't match, `gen_vectors` can write the expected export out again for debugging. This is decision 3.

## What stays

- **Effect signatures** (`effects.md` Section 3): CDDL shapes and safety, checked by the `effects`
  family's checker. The `effects` family keeps only these.
- **The machine** (`effects.md` Section 5): start and resume, and traces over every response. It
  becomes each library's definition, with `effects.md` keeping the language-neutral description.
- **Running** (`effects-v1.md`): runs, grants, outcomes and transcripts. #147 builds outcome
  checking and does not depend on this doc.

## Spec changes, in order

These are two PRs, expand then contract:

1. **Expand.** `lean4.md` Section 10, "Programs": the library's declarations with their references
   in 4.35.0's language, how data maps to Lean terms, and steps as `rfl` goals. `effects-v1.md`
   accepts a `lean4` program goal. Vectors: getter accepted, tracker rejected, `tracker_fails`
   accepted, `double` accepted, four steps (one rejected). #141 is rebuilt as this PR, without its
   `core.md` rule.
2. **Contract.** `effects.md` drops effects goals (Sections 4, 6 and 7, and Appendix A).
   `effects-v1.md`'s `requested` entry names `signature` instead of `use`.

## Decided

Nolan agreed to each recommendation on 2026-12-21.

1. **The signature hash is a string in the goal, not a link.** The goal object therefore doesn't
   list `http` among its references, so fetching a goal doesn't fetch its signatures. A runner
   fetches each signature by hash when it checks the grant. The alternative is a new kind of
   reference in `lean4` kernel form that points at a non-Lean object, which changes every `lean4`
   implementation for one lookup. **Decided: a string.**
2. **#147's transcripts say `"use": 0`.** **Decided: #147 merges as it is**, and the contract PR changes the
   field, so neither PR waits on the other.
3. **Export hashes in vectors.** Should a composition give the hash of its expected export instead
   of the export itself, for every `lean4` composition? **Decided: yes, as its own small PR
   before the expand PR.**
