# Objects carry the facts Lean states about a declaration

Lean states facts about its declarations: that a type is recursive, or that its values are equal to
their parts put back together. The lean4 format has a fixed place for two of them. Lean 4.38
dropped one of the two and added five, so its types can't be written. This doc proposes that an
object carry every such fact by name, so that the next one needs no new format.

**Status: built, as the family of `spec/languages/lean4-facts.md`.** Building it showed two more things
that 4.38 needs, which are in that family too: its kernel finds more constants by name (`ByteArray`,
`UInt8.ofNat`), and it has byte array literals. The model below runs on the tree before that, `c72ef05`.

## The rule

Each definition object has `facts`, a map for each of its members in order (a type, its
constructors and its recursors are members of one object). It replaces `rec` and `reflexive`:

```
"facts": [+ { * tstr => fact }]          ; a field that Lean states, by Lean's name for it

fact = 0 / 1 / tstr                      ; false, true, text
     / ["nat", uint]                     ; a count
     / ["name", reference]               ; another declaration
     / ["level", uint] / ["expr", uint]  ; positions in the object's own table
     / ["list", [* fact]] / ["map", { * tstr => fact }]
```

- **Reading.** A field that the format has no place for is a fact. It is kept, not interpreted.
- **Writing.** Composition writes each fact back as a field. Lean's kernel judges it.

## What a number means

In an export, `"numFields": 2` is a count, and `"name": 2` is the second name in that file. Nothing
in the file tells them apart, and a wrong guess gives one type a different ID in every file:

| A made-up field of `P` that holds an expression | `P`'s ID in two files that number it differently |
| --- | --- |
| read as an expression | `qeh4ji` and `qeh4ji` |
| read as a count | `jkzoti` and `3darx4` |

Lean knows: its own structure for a constructor says `numFields : Nat` and `induct : Name`.
`Kinds.lean` prints this for every field, and nobody writes it by hand. In 4.35.0 and 4.38.0-rc2
the fields it prints are exactly the export's, by the same names (51 and 55).

So the spec has that table, and a check compares it with each new Lean release:

- **true, false and text** need no entry. They are carried as they are.
- **a number** with an entry is carried as what it is. Without one it is refused.

A new entry changes the reader and no object: the format already has a place for each kind, so no ID
changes.

## One example

`P.below` is a type Lean 4.38 generates for a recursive proof about `P : Prop`:

```
4.37:  "rec": 1, "reflexive": 0
4.38:  "facts": [{"hasEta": 0, "hasLargeElim": 0, "hasProjections": 0,
                  "isImpredicative": 1, "isK": 0, "isRec": 1}, ...]
```

`LEAN=<toolchain> python3 docs/2026-12-31-facts-lean-states/model.py` runs the rule on 4.38.0-rc2's own
export of the built-ins and four theorems, in about 40 s:

| Tried | Result |
| --- | --- |
| The four theorems, written back from objects alone | 4.38's kernel accepts each |
| Eight made-up facts, one of each kind, on a type, constructor, recursor, definition, opaque, axiom and `Quot.mk` | the ID changes, is the same in two files numbered differently, and every value is written back |
| Real fields (`cidx`, `induct`, `all`, `numMotives`) read as if they were new | right from Lean's table alone, and the kernel accepts what is written |
| A made-up fact on `Nat`, a built-in | a new language appears, with no version named anywhere |
| Each of 4.38's six facts flipped, on `P`, `P.below` and `Prod` (18 flips) | the kernel refuses 16 |

## Why carry them and not compute them

**A fact can be a choice.** The two flips that the kernel accepts are `isImpredicative` on `P` and on
`P.below`. Lean takes the type with either value, so the rest of the declaration doesn't determine
it. Lean's own code sets it by hand for `P.below`; the ordinary computation gives the other value.

Computing the facts matches Lean for all 7,583 types of Mathlib and its imports, and fails for
`P.below`. A program that computes them would also have to follow each change to Lean's rules.

**A wrong fact can't prove anything.** A fact in an object is a claim like the rest of the
declaration. The kernel that checks the proof checks it too, or accepts both values, and then the
two types have two IDs.

**The cost:** if Lean states something that doesn't matter, declarations that differ only in it get
two IDs, and answers about one aren't found for the other.

## What is still refused

| A new field on | Why |
| --- | --- |
| a theorem | It is two objects, a goal and a construction. On the wrong one it would separate a goal from its answers. |
| an expression, or a new kind of one | It can refer to other declarations, and a translator has to find those. |
| a recursor's rule | It isn't a member. Lean has never added one. |

One more limit: composition writes theorems and open goals as declarations of its own. If a later
Lean requires a new field on every definition or axiom, composition has to be told what to write
for those. Lean's reader refuses the file until then.

## What happens to existing objects

The CDDL is part of every ID. So the new form is a second family, with its own CDDL file, and the
first stays as it is:

| Lean's export says | Family | IDs |
| --- | --- | --- |
| format 3.1.0 (Lean 4.35 to 4.37) | today's | unchanged |
| format 3.2.0 or a later 3.x (Lean 4.38 on) | the new one | new, as `Nat` itself now differs |

This is the only place a version chooses anything, and it does so once.

Cost: a type from before 4.38 can't be carried into a 4.38 language
(`docs/2026-12-17-carry-across-releases.md`), since nobody stated its facts. It is translated again
from 4.38's export. Carrying isn't built yet, so nothing that works today stops.

## Specs and programs

| Kind | Affected | Goal, construction, checker |
| --- | --- | --- |
| proof | yes, through the declarations it uses | same forms; Lean 4.38's kernel |
| pure program | yes, the same way | same |
| effectful program | no | `effects` has its own forms |

## Decisions

- Nolan, 2026-12-31: plan a system that works when new facts are needed, whether or not today's can
  be computed.
- Nolan, 2026-12-31: carry facts by name, without interpreting them, and refuse what can't be
  carried.
- Nolan, 2026-12-31: carry more than booleans, on more than types, and settle what kind of number a
  field holds.

## Open questions

1. **Which format version does composition write?** It is given a release and a commit today, and
   3.1.0 is fixed. **Recommendation: give it the format version too, from the Lean that will read
   the file.**
2. **When to build it?** Lean 4.38 is a release candidate, and nothing on it works with `by cronch`
   until this exists. **Recommendation: now.**
