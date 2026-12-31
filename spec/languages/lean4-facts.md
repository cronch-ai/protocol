# Cronch Federation Protocol: Lean 4 with Facts (`lean4`)

**Status:** Editor's Draft\
**Forms:** `lean4-facts.cddl`

## Abstract

Lean's kernel holds facts about a declaration besides its type and value: that a type is recursive,
or that its values are equal to their parts put together. A release can add one. This document
defines a second family of Lean 4, in which a definition carries every such fact under the name
that Lean gives it, so that a release with a new one needs no new form. It also has the byte array
literals of Lean 4.38, and the constants that its kernel finds by name.

## 1. Introduction

Everything in [LEAN4], `lean4.md`, holds for this family, with the changes given here. "MUST" and
the other key words are to be read as [LEAN4], Section 1.2, says.

The declarations of a release are in one of the two families, by the format version of its exports
([LEAN4], Section 6.3):

| Format version                   | Lean                | Family                         |
| -------------------------------- | ------------------- | ------------------------------ |
| `3.1.0`                          | `4.35.0` to `4.37.1` | [LEAN4]                       |
| `3.2.0`, and any later `3.x.y`   | `4.38.0-rc2` on     | this one                       |

Any other version has no family. The family object of this one has the `name` `"lean4"`, as that of
[LEAN4] has, and its `forms` are the bytes of `spec/languages/lean4-facts.cddl`. Its languages are a
base language and one for each built-in table, as in [LEAN4], Section 2, whose `family` links to it.
No language is in both families, so no definition is.

Note: A change to the forms of [LEAN4] would change its family's content hash, and with it that of
every object of every release. A second family leaves them as they are. This one is not to need a
third when Lean states something new.

The built-in table of a release's language ([LEAN4], Section 5) has the 57 rows of [LEAN4],
Appendix A, and then a row for each built-in of Appendix B that the release's format version has, in
its order. A reader MUST accept any rows after the 57 whose names are distinct and not empty and
whose roles are `kernel` or `block`: composition gives each of those constants its Lean name.

Note: Lean's kernel finds these by name. A constant that a release's kernel knows and the table
lacks gets another name in an export, and the kernel then refuses proofs that hold. A later
release whose kernel knows more needs more rows in Appendix B, and its language is then another
one; those of earlier releases stay as they are.

### 1.1. Literals

The literal nodes of [LEAN4], Section 4.1, are these:

| Node                 | Expression                              | References                                                   |
| -------------------- | --------------------------------------- | ------------------------------------------------------------ |
| `["nat", n, r]`      | as in [LEAN4]                           | `Nat`                                                        |
| `["str", s, ...]`    | the string literal `s`                  | `String.ofList`, `Char.ofNat`, `ByteArray` and `UInt8.ofNat` |
| `["bytes", b, ...]`  | the byte array literal of the bytes `b` | `ByteArray` and `UInt8.ofNat`                                |

A `str` or a `bytes` node has the references of those built-ins, in that order, after its value. An
export writes a byte array literal as `{"byteArrayVal":h,"ie":i}`, where `h` is the bytes in
lowercase hexadecimal. Its identity key ([LEAN4], Section 8) is that of `["bytes", b]`.

Note: Lean 4.38's kernel turns the bytes of a string into a byte array literal, and the data of
that into `Array.mk` of a list of `UInt8.ofNat` applications.

## 2. Facts

Each of the forms of a definition ([LEAN4], Section 4.4) has one more key, and a type of a
`lean4/inductive` has neither `rec` nor `reflexive`:

```cddl
facts = { * tstr => fact }

fact = 0 / 1 / tstr / ["nat", uint] / ["name", reference] / ["level", uint] / ["expr", uint]
  / ["list", [* fact]] / ["map", facts]
```

`facts`, in a definition, is a list with one map for each constant that the definition declares, in
the order of their positions ([LEAN4], Section 4.2): one map in a `lean4/def`, `lean4/opaque` or
`lean4/axiom`. A map gives each field that Lean states of the constant, and that the form has no
other place for, its value:

| Fact             | Value                                                                     |
| ---------------- | ------------------------------------------------------------------------- |
| `0`, `1`         | false, true                                                               |
| a text string    | that text                                                                 |
| `["nat", n]`     | the count `n`                                                             |
| `["name", r]`    | the constant that the reference `r` names                                 |
| `["level", i]`   | the level `l`, where the expression at index `i` of `exprs` is `["sort", l]` |
| `["expr", i]`    | the expression at index `i` of `exprs`                                    |
| `["list", v]`    | a list of these                                                           |
| `["map", m]`     | fields, each with one of these                                            |

A constant's record has one of the kinds of Appendix A. The fields that a form has another place
for are those of the export's records in [LEAN4], Section 6.3, except `isRec` and `isReflexive`. A
map MUST NOT have one of them as a key.

The facts of each constant are one more part of the definition ([LEAN4], Section 4.1), after every
other, in the order of the constants. Its universe parameters are the constant's, and its roots
are the indices in its `level` and `expr` facts. Facts are visited in ascending bytewise order of
their fields, and a list's in its order. A `name` fact's reference is one of the definition's
references, under the same rules as any other.

Note: A fact is a claim of the definition, as its type is. A node that doesn't know what a fact
means keeps it, and the kernel that checks the definition judges it. Lean 4.38.0-rc2 refuses `Nat`
with `hasEta`, and accepts `inductive P : Prop` with `isImpredicative` either true or false: those
are two definitions.

## 3. Composition

Composition ([LEAN4], Section 6.2) is given the format version of the exports that the checking
release reads, with the release and its commit. It fails if the version is not one of the family of
the release's language. Both versions in the `meta` line ([LEAN4], Section 6.3) are that version.

The record of each constant has its facts too, each a field under its own name, and all of the
record's keys in bytewise order. A type's record has `isRec` and `isReflexive` only if they are
facts. A fact is written as

| Fact                                        | JSON                                              |
| ------------------------------------------- | ------------------------------------------------- |
| `0`, `1`                                    | `false`, `true`                                   |
| a text string                               | that string                                       |
| `["nat", n]`                                | `n`                                               |
| `["name", r]`                               | the number of the name of the constant that `r` names |
| `["level", i]`                              | the number of the level                           |
| `["expr", i]`                               | the number of the expression                      |
| `["list", v]`                               | an array                                          |
| `["map", m]`                                | an object                                         |

Writing a declaration uses, after everything else, each constant's facts in the order of the
constants: the items of their part, then the names of the constants that they name.

## 4. Translation

An export of a format version of this family is read as [LEAN4], Section 9, says, except that a
record of Appendix A's kinds may have fields besides those of [LEAN4], Section 6.3. Each of them is a
fact of its constant.

A number in an export is a count, or the number of a name, a level or an expression, and doesn't say
which. What a number in a field holds is what Appendix A gives for the field, `Nat`, `Name`, `Level`
or `Expr`; in a list, for each of its elements; and in an object, for the field's name, a period, and
the name of the inner field. A `Name` is the constant of that name. A translator MUST refuse a number
in a field that Appendix A doesn't have, and a null, a negative number or a fraction in any.

A declaration is translated after every constant that its facts refer to, and has no translation if
one of those has none.

Note: Reading a number as a count when it is the number of an expression would give one
declaration a different content hash in every export. Appendix A is what Lean's own structures say,
printed by `tools/lean4/Fields.lean`. Adding a field to it changes no form and no object.

Note: A theorem becomes a goal and a construction, and a fact would have to be of one of them. An
expression that a translator doesn't know could refer to a constant. So a new field of either, or of
a recursor's rule, is refused.

## 5. References

[LEAN4]
: "Cronch Federation Protocol: Lean 4 (`lean4`)", `spec/languages/lean4.md`.

## Appendix A. Fields

What each field of an export's records holds, by the kind of record: `Bool` or `Other` if it holds no number.
A list is of what is given.

| Field | Holds |
| --- | --- |
| `axiom.isUnsafe` | Bool |
| `axiom.levelParams` | Name |
| `axiom.name` | Name |
| `axiom.type` | Expr |
| `ctors.cidx` | Nat |
| `ctors.induct` | Name |
| `ctors.isUnsafe` | Bool |
| `ctors.levelParams` | Name |
| `ctors.name` | Name |
| `ctors.numFields` | Nat |
| `ctors.numParams` | Nat |
| `ctors.type` | Expr |
| `def.all` | Name |
| `def.hints` | Other |
| `def.levelParams` | Name |
| `def.name` | Name |
| `def.safety` | Other |
| `def.type` | Expr |
| `def.value` | Expr |
| `opaque.all` | Name |
| `opaque.isUnsafe` | Bool |
| `opaque.levelParams` | Name |
| `opaque.name` | Name |
| `opaque.type` | Expr |
| `opaque.value` | Expr |
| `quot.kind` | Other |
| `quot.levelParams` | Name |
| `quot.name` | Name |
| `quot.type` | Expr |
| `recs.all` | Name |
| `recs.isUnsafe` | Bool |
| `recs.k` | Bool |
| `recs.levelParams` | Name |
| `recs.name` | Name |
| `recs.numIndices` | Nat |
| `recs.numMinors` | Nat |
| `recs.numMotives` | Nat |
| `recs.numParams` | Nat |
| `recs.rules` | Other |
| `recs.type` | Expr |
| `types.all` | Name |
| `types.ctors` | Name |
| `types.hasEta` | Bool |
| `types.hasLargeElim` | Bool |
| `types.hasProjections` | Bool |
| `types.isImpredicative` | Bool |
| `types.isK` | Bool |
| `types.isRec` | Bool |
| `types.isReflexive` | Bool |
| `types.isUnsafe` | Bool |
| `types.levelParams` | Name |
| `types.name` | Name |
| `types.numIndices` | Nat |
| `types.numNested` | Nat |
| `types.numParams` | Nat |
| `types.type` | Expr |

## Appendix B. More Built-ins

The rows of a language's table after those of [LEAN4], Appendix A, with the first format version
whose releases have each.

| Lean name | Role | Since |
| --- | --- | --- |
| `Array.mk` | kernel | `3.2.0` |
| `ByteArray` | kernel | `3.2.0` |
| `ByteArray.size` | kernel | `3.2.0` |
| `ByteArray.getAsNat!` | kernel | `3.2.0` |
| `UInt8` | kernel | `3.2.0` |
| `UInt8.ofNat` | kernel | `3.2.0` |
| `Array` | block | `3.2.0` |
| `Array.rec` | block | `3.2.0` |
| `ByteArray.mk` | block | `3.2.0` |
| `ByteArray.rec` | block | `3.2.0` |
| `UInt8.ofBitVec` | block | `3.2.0` |
| `UInt8.rec` | block | `3.2.0` |
