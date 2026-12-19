# The Lean host binding for effects

An effects goal says which operations a program may request and what every run must satisfy
(`spec/languages/effects.md`). Nothing yet says how a checker decides that a construction meets
one: `effects.md` Section 7 asks each host language for a binding, and Appendix A only sketches
one for `lean4`. Until there is a binding, "anyone requests a program and gets something they can
check" has no check behind it.

This doc settles the binding for `lean4`, and the one core rule it needs. It **expands**: it
changes `spec/languages/lean4.md` (a new Section 10), `spec/languages/effects.md` (Appendix A goes)
and `spec/core.md` (Section 4.5, one sentence). PR #141 is the build.

## One example

The HTTP getter: take a URL, GET it once, halt with the response.

The effects goal, as a requester writes it:

```
{"type": "goal", "language": <effects>,
 "spec": {"type": "effects/goal", "host": <lean4 at 4.35.0>,
          "uses": [{"signature": <http>, "operations": ["get"]}],
          "ensures": {"type": "lean4/expr", "uparams": 0, "levels": [],
                      "exprs": [["const", ["def", <Ensures>], []]]}}}
```

`Ensures input t` says: every run `t` is a prefix of `[GET url, answered r, halted r]`.

**Step 1: derive a Lean goal from it, without Lean.** Read `uses` as a list of operation lists,
`[["get"]]`, and put it and `ensures` under one fixed definition `Goal`:

```
host goal = Goal [["get"]] Ensures
Goal uses E = { m : Machine // ∀ input t, m.Trace input t → Allowed uses t ∧ E input t }
```

That is 18 expression nodes, built from bytes by a fixed recipe, so every node gets the same
content hash: `bafyreiexukz5gssrwudvve6u5opko724m5ecnwausg6mvwg3p5qsp74vqm`. Lean elaborates
`Goal [["get"]] Ensures` to exactly these nodes.

**Step 2: check a construction against it with Lean's kernel, as any `lean4` goal.**

| Construction                                        | Lean 4.35.0's kernel |
| --------------------------------------------------- | -------------------- |
| `⟨getter, getter_ok⟩`                               | accepted             |
| `⟨tracker, getter_ok⟩` (pings a tracker URL first)  | rejected             |
| `tracker_fails`: no proof pairs with `tracker`      | accepted             |

The tracker requests only `http.get`, so comparing its requests with a grant lets it through.
Only the host goal catches it. That is the claim this design has to make true.

**Step 3: run it.** A runner needs each next action. The binding defines it as a goal the kernel
closes by `rfl`:

```
(getter.start ⌜"https://example.com/"⌝).2 = ⌜request 0 "get" {uri: "https://example.com/", fields: []}⌝
```

`⌜d⌝` writes a datum as a Lean term (a `nat` literal, a string literal, lists). A runner may compute
the action any way it likes (compiled code), but the action it takes must be the one this goal
names.

The Lean source of all of this is `vectors/lean4/Effects.lean` in #141 (compiles on 4.35.0, no
`sorry`). Run it with `lean Effects.lean`.

## Specs and programs

| Kind              | Goal                                    | Construction            | Checked by       |
| ----------------- | --------------------------------------- | ----------------------- | ---------------- |
| proof             | `¬ ∀ input t, tracker.Trace … → …`      | `tracker_fails`         | Lean's kernel    |
| pure program      | effects goal, `uses: []` → `Goal [] EnsuresDouble` | `⟨double, double_ok⟩` | Lean's kernel |
| effectful program | the getter's goal → `Goal [["get"]] Ensures` | `⟨getter, getter_ok⟩` | Lean's kernel |

One path for all three: a pure program is the effects goal with no uses, and both kinds of program
become ordinary `lean4` goals before anything is checked.

## The core rule

A check run names one goal (`core.md` 4.5). For an effects construction, which one?

> Where a language defines acceptance against its goals as acceptance against a goal of another
> language that it derives from them, as `effects` does with its host, a check run MUST name the
> derived goal.

So the getter's check run names `bafyreiexukz…`, the host goal, signed by a plain `lean4` checker.
A reader who wants the effects goal derives the host goal from its bytes (step 1) and looks for
check runs on that. The rule says nothing about Lean: any host with a binding works the same way.

## Decisions

Made in this doc, for review:

1. **The binding is fixed Lean declarations**, `Data`, `Action`, `Event`, `Machine`,
   `Machine.Trace`, `Permits`, `Allowed`, `Goal`. In each language of `lean4` they are the objects
   that translating them gives. The vectors list their references in 4.35.0's language.
2. **`ensures` must be kernel form** (`lean4/expr`, no universe parameters). Deriving the host goal
   then needs no Lean.
3. **A step is a goal closed by `rfl`**, so the kernel alone decides it, and compiled code is an
   optimization that is checked against it.
4. **Bytes are `List UInt8`**, not `ByteArray` as in Appendix A: fewer objects, the same bijection.

## Open questions

1. **Does a check run name the host goal or the effects goal?** The alternative is that it names the
   effects goal, with a new kind of checker that derives internally. That adds a checker kind and a
   second hash for one verdict, for no new guarantee. **Recommend: the host goal (the rule above).**
2. **Source-form `ensures`?** Letting a requester write `ensures` as Lean text would need Lean to
   derive the host goal. **Recommend: kernel form only for now.** A requester translates once.
3. **Vector size.** Each new vector carries its full Lean input, so `vectors/lean4.json` grows from
   3 MB to 12 MB. **Recommend: accept it for now**, and split exports into files if it grows again.
