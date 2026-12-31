# Cronch Federation Protocol: Lean 4 (`lean4`)

**Version:** 3\
**Status:** Draft

## Abstract

This document defines `lean4`, the language family ([CORE], Section 4.1) under which goals are
types of Lean 4 and constructions are their terms: a goal that is a proposition is constructed by a
proof, and a goal that is a type of data by a program. A goal, a construction or a definition is
in one of two forms ([CORE], Section 7.1): **source**, Lean text and the release of Lean that
elaborates it, or **kernel**, a declaration or expression of Lean's kernel in which every constant
is named by a link to the object that declares it. Kernel form needs no elaborator, so
any declaration of any Lean library can be an object, and a construction is checked by Lean's
kernel on an export of exactly what it uses. A language of this family is fixed by its built-ins,
the constants Lean's kernel knows by name: every release of Lean whose built-ins translate to the
same objects makes the same language, so that objects and identity hashes are shared across
releases, and each release's kernel is a checker of its language.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the family's forms (Sections 3 and 4) and the languages it makes
(Sections 2 and 5), and what its checkers decide: composition, by which a checker forms the input
of Lean's kernel (Section 6), and acceptance (Section 7). Composition and acceptance are part of
the checkers ([CORE], Section 7), and are specified here so that checkers built from any release
agree on what they compose. It also defines an identity function for `reuse/v1` (Section 8), and
the translation by which a node turns a declaration that Lean elaborated into kernel form, and
a release's built-ins into its language (Section 9). Section 10 defines programs: a program's
goal is a goal in this family, so a program is checked as a proof is.

How a node produces terms, by tactics, search or a model, is outside the scope of this document,
as is the choice of checker ([CORE], Section 4.2).

Note: How the sections fit together. A construction in source form is checked by elaborating it.
A construction in kernel form is checked by forming an export and handing it to a kernel.
Translation connects the two forms, and a goal in either form has one identity hash.

```mermaid
flowchart LR
  source["source-form construction<br/>(Section 3)"]
  module["module"]
  kernel["kernel-form objects<br/>(Section 4)"]
  export["export<br/>(Section 6.3)"]
  accepted(["accepted"])
  goal["goal, in either form"]
  identity(["identity hash"])
  source -->|"source composition (Section 6.1)"| module
  module -->|"a release elaborates it, its kernel accepts it (Section 7.1)"| accepted
  module -.->|"translation of what was elaborated (Section 9)"| kernel
  kernel -->|"kernel composition (Section 6.2)"| export
  export -->|"Lean's kernel accepts it (Section 7.2)"| accepted
  goal -->|"elaborated type, then keys (Section 8)"| identity
```

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Release
: A release of Lean 4 [LEAN], named by its version without the release tag's leading `v`, for
  example `4.35.0`.

Source object, kernel object
: An object whose `spec`, `term` or `body` is in source form (Section 3) or in kernel form
  (Section 4).

Table
: The levels and expressions of a kernel-form item, each listed once (Section 4.1).

Reference
: The way a kernel-form expression names a constant: by a link to an object, or within its own
  object (Section 4.2).

Cited goal
: A goal that a goal or a construction links to. Checking assumes it (Section 7).

Built-in
: A constant that Lean's kernel recognizes by its name, or that this document names, listed in
  Appendix A, whose reference a language's built-in table gives (Section 5).

Export
: The input of Lean's kernel that composition forms, in the format of `lean4export`
  [LEAN4EXPORT] (Section 6.2).

Well-formed
: Of an object: meeting every requirement of Sections 3 and 4. Only well-formed objects are
  composed or checked.

## 2. Languages

The family `lean4` is the language family object ([CORE], Section 4.1) whose `name` is `"lean4"`
and whose `forms` are the bytes of `spec/languages/lean4.cddl`. A language of `lean4` is a language
object whose `family` links to it and whose `prelude` is a built-in table (Section 5):

1. the **base language**, whose table is empty. The built-ins, and every declaration they use,
   are declared in it; and
2. the **language of a release** of Lean, whose table gives each built-in the reference that
   translating the release's own declaration of it gives (Section 9).

Every goal and definition of this family links to one of them as its `language`. A built-in's
declaration links to the base language, never to a language whose table names it, so no object
links to itself through its language.

Two releases make the same language exactly when their built-ins translate to the same objects.
The release is not asked: the language is computed from the release's declarations alone.

| Release      | Commit                                     | Language                   |
| ------------ | ------------------------------------------ | -------------------------- |
| `4.35.0`     | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | A                          |
| `4.36.0-rc2` | `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` | A                          |
| `4.37.0-rc1` | `0b77e12952ad39077d80d8bd6b66d601f225c321` | B: 9 of the 57 built-ins differ |
| `4.37.0`     |                                            | B                          |

A release whose exports have a later format version than 3.1.0 (Section 9), as `4.38.0-rc2` does, has
its language in another family of Lean 4, `spec/languages/lean4-facts.md`.

The 9 built-ins that differ between A and B are `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`,
`String`, `String.ofList`, `String.ofByteArray`, `String.rec` and `autoParam`: their
declarations, or ones they use, changed between the releases. `vectors/lean4.json` gives the
content hashes of the family, of the base language and of A and B.

A release's kernel, built from its sources, is a checker of its release's language ([CORE],
Section 7), published as a `tool` object ([CORE], Section 4.6). Two releases of one language whose
kernels disagree are two checkers that disagree: the kernel of `4.37.0-rc1` accepts the export of
`vectors/lean4/EtaPartial.lean`, and that of `4.35.0` refuses it, in the same language if both
made one. A node's trust decides between them. `tools/lean4/check_release.py` reports where a
candidate release's built-ins and verdicts differ from a release that a node already trusts.

Note: The elaborator and the prelude of Lean change with nearly every release, and its kernel
rarely. A source object names its own release (Section 3), and a kernel object depends on no
release at all. A declaration whose kernel form is the same in two releases of one language is one
object, so importing a library after such a release shares every declaration that did not change.
An object's `language` is part of its content, so no object is shared between two languages,
except the built-ins' own declarations and what they use, which are in the base language.

## 3. Source Form

### 3.1. Encoding

A source-form `spec` or `term` is a form ([CORE], Section 7.1):

```cddl
lean4-source = {
  "type": "lean4/source",
  "release": tstr,
  "text": tstr,
  "links": [* reference],
}
```

`release`
: The release that elaborates the text. Only a release whose language is the object's (Section 2)
  checks it.

`text`
: Lean text (Section 3.2).

`links`
: The references that the text makes (Section 3.6), each a `goal` or `value` reference
  (Section 4.2), in strictly ascending order of their encodings, and therefore without
  repetition.

Every source-form object involved in one composition (Section 6.1) MUST have the same `release`.
A definition has no source form.

### 3.2. Lean Text

Lean text is a string of characters that

1. is not empty;
2. contains no control character other than U+0009 (tab) and U+000A (line feed): no carriage
   return, and no character from U+0000 to U+001F or U+007F otherwise; and
3. neither begins nor ends with U+0009, U+000A or U+0020 (space).

Note: A producer obtains Lean text from source by replacing each CR LF with LF and removing
leading and trailing whitespace. Without these rules, one proof saved by two editors would have
two content hashes.

### 3.3. Goals

A source-form goal's text is a single type, as it is written after the colon in
`def t : <spec> := ...`: a proposition, such as the statement of a theorem, or a type of data,
such as `{ f : List Nat -> List Nat // forall l, (f l).length = l.length }`.

Its text may cite goals and constructions by the names of Section 3.5. Every object it links to
MUST be in source form. A goal thereby states a property of a construction, or asks for the value
of a program at an input:

```
{ y : Nat // y = bafyreidhinsvoa7pd6k5rbxhd4sdz5q62shcd73n3q4o7z7k5tb6cwupoe 41 }
```

### 3.4. Constructions

A source-form construction's text is a single term of the type of the goal it is checked
against, as it is written after `:=` in `def t : <spec> := <term>`: a proof, or a program. It may
be a tactic block, such as `by simp`. It satisfies only a source-form goal (Section 7.1).

Every goal that it links to MUST be in this language and in source form, as MUST every
construction it cites by value. The goals it links to are its holes ([CORE], Section 4.3).

Note: A source-form object cites only source-form objects, since elaboration over the prelude
cannot see a kernel object. A kernel-form construction may satisfy a source-form goal
(Section 7.3).

### 3.5. Names

The name of an object is the text representation of its content hash ([CORE], Section 3.2): 59
characters that begin with `bafyrei`. A text writes each reference as the name of the object it
names: `["goal", g]` as the name of `g`, and `["value", c, g]` as the name of `c`.

Note: The text does not say which kind of reference a name is; `links` does. A goal and a
construction never share a content hash, so each name matches at most one reference.

### 3.6. References

The names of a text are found in its bytes, encoded in UTF-8 [RFC3629], with no Lean toolchain.
Each occurrence of the bytes `bafyrei` in it begins a name.

The 59 bytes that begin at each occurrence MUST be the text representation of a content hash, and
the byte before it, if any, MUST NOT be an ASCII letter or digit, `_` or `'`, so that a name never
ends a longer identifier. The text's `links` MUST hold exactly one reference for each distinct
name: a `goal` reference to the goal with that content hash, or a `value` reference to the
construction with it. A text may use a name more than once.

Note: An occurrence inside a Lean comment or string literal is a name too. This keeps the rule
independent of Lean's syntax, at the cost of refusing a term that mentions a name it does not use.

## 4. Kernel Form

A kernel-form `spec`, `term` or `body` is a typed form ([CORE], Section 7.1) that holds a table of
levels and expressions (Section 4.1) and, for a definition, the parts of a declaration of Lean's
kernel that refer to the table. It is one of:

| `type`            | Field           | Holds                                                     |
| ----------------- | --------------- | --------------------------------------------------------- |
| `lean4/expr`      | `spec`, `term`  | an expression: a goal's type, or a construction's value   |
| `lean4/def`       | `body`          | a definition: its type, its value and a hint              |
| `lean4/opaque`    | `body`          | an opaque definition: its type and its value              |
| `lean4/axiom`     | `body`          | an axiom: its type                                        |
| `lean4/inductive` | `body`          | a block of inductive types, constructors and recursors    |
| `lean4/quot`      | `body`          | the four constants of `Quot` that Lean's kernel builds in |

Note: A theorem of Lean is a goal, whose `spec` is its type, and a construction, whose `term` is
its value, so that it is found and reused by its type. Definitions that a term unfolds are
definitions.

### 4.1. Tables

Every kernel form has the keys `uparams`, `levels` and `exprs`. `uparams` is the number of its
universe parameters, which are referred to by position from 0. `levels` and `exprs` are arrays of
**nodes**, each an array whose first element names its kind:

| Level node        | Means                                     |
| ----------------- | ----------------------------------------- |
| `["zero"]`        | the level 0                               |
| `["succ", l]`     | the successor of level `l`                |
| `["max", a, b]`   | the maximum of levels `a` and `b`         |
| `["imax", a, b]`  | the impredicative maximum of `a` and `b`  |
| `["param", i]`    | the universe parameter at position `i`    |

| Expression node            | Means                                                     |
| -------------------------- | --------------------------------------------------------- |
| `["bvar", i]`              | the bound variable with de Bruijn index `i`               |
| `["sort", l]`              | the sort at level `l`                                     |
| `["const", r, [l, …]]`     | the constant that reference `r` names, at those levels    |
| `["app", f, a]`            | `f` applied to `a`                                        |
| `["lam", t, b]`            | a function whose binder has type `t`, with body `b`       |
| `["forall", t, b]`         | a dependent function type: binder type `t`, body `b`      |
| `["let", t, v, b]`         | `b` with a bound variable of type `t` and value `v`       |
| `["nat", n, r]`            | the natural number literal whose decimal text is `n`      |
| `["str", s, o, c]`         | the string literal `s`                                    |
| `["proj", r, i, e]`        | field `i` of `e`, whose type is the structure `r` names   |

Each `l`, `a`, `b` or `i` in a level node, and each level in an expression node, is the index of
a level in `levels`; each `f`, `a`, `t`, `v`, `b` or `e` in an expression node is the index of an
expression in `exprs`. `i` in `bvar`, `param` and `proj` is an unsigned integer. `n` is a text
string of decimal digits with no leading zero, other than `"0"`. `s` is a text string. `r`, `o`
and `c` are references (Section 4.2). A literal names the built-ins that Lean's kernel unfolds it
to, so that its object links to them: `r` in a `nat` node is the reference of `Nat`, and `o` and
`c` in a `str` node those of `String.ofList` and `Char.ofNat` (Section 5). Neither is a `goal` or
`value` reference.

Note: The literal `"hi"` is the node
`["str", "hi", ["def", <String.ofList>], ["def", <Char.ofNat>]]`, where each `<…>` is the link
that the language's table gives; the object that holds it links to both definitions, so a node that follows its
links fetches everything that composing it needs.

A table is **canonical**: it lists exactly the levels and expressions that its **roots** reach,
each once, in the order in which a depth-first, post-order traversal first finishes them. The
roots are the expressions that the form's other keys name, in the order of the table below, and
the traversal visits an expression's levels before its subexpressions, and the children of each
node in the order the node lists them. Two nodes are the same if they are equal arrays. So each
node refers only to nodes before it, and a declaration has exactly one table.

| Form              | Roots, in order                                                         |
| ----------------- | ----------------------------------------------------------------------- |
| `lean4/expr`      | the expression, which is the last of `exprs`                            |
| `lean4/def`       | `ty`, then `value`                                                      |
| `lean4/opaque`    | `ty`, then `value`                                                      |
| `lean4/axiom`     | `ty`                                                                    |
| `lean4/inductive` | each type's `ty`, each constructor's `ty`, then each recursor's `ty` and each of its rules' `rhs` |
| `lean4/quot`      | each constant's `ty`                                                    |

Note: Binder names, binder information, the non-dependence flag of a `let`, and metadata are not
part of a kernel form. They do not change what a term means, and leaving them out gives a
declaration one form however it was written.

### 4.2. References

A reference is one of:

| Reference           | Names                                                                     |
| ------------------- | ------------------------------------------------------------------------- |
| `["def", d]`        | the constant that the definition `d` declares (`def`, `opaque` or `axiom`) |
| `["member", d, i]`  | the constant at position `i` of the definition `d` (`inductive` or `quot`) |
| `["self", i]`       | the constant at position `i` of this definition                           |
| `["goal", g]`       | the goal `g`, by its statement                                            |
| `["value", c, g]`   | the construction `c`, by its value, as a construction of the goal `g`     |

Each `d`, `g` and `c` is a link ([CORE], Section 3.2), and each `i` an unsigned integer. The
positions of a `lean4/inductive` definition are its types, then the constructors of each type in
order, then its recursors; those of `lean4/quot` are `Quot`, `Quot.mk`, `Quot.lift` and
`Quot.ind`.

A cited goal contributes only its statement to a composition, as an assumption, and a
construction cited by value contributes its term too (Section 6.2). A term cites by value only
what Lean's kernel must reduce through, such as a program whose value a goal asks for, or a proof
that a definition by well-founded recursion reduces through. A `value` reference relies on `c`
satisfying `g`, as a `goal` reference relies on `g` being satisfied.

### 4.3. Expressions

```cddl
lean4-expr = {
  "type": "lean4/expr",
  "uparams": uint,
  "levels": [* level-node],
  "exprs": [+ expr-node],
}
```

A goal's `spec` is the type it asks for. A construction's `term` is a value of its goal's type,
with the same `uparams`.

### 4.4. Definitions

```cddl
lean4-def = {
  "type": "lean4/def",
  "uparams": uint, "levels": [* level-node], "exprs": [+ expr-node],
  "ty": uint, "value": uint,
  "hints": "opaque" / "abbrev" / uint,
}

lean4-opaque = {
  "type": "lean4/opaque",
  "uparams": uint, "levels": [* level-node], "exprs": [+ expr-node],
  "name": lean4-name, "ty": uint, "value": uint,
}

lean4-axiom = {
  "type": "lean4/axiom",
  "uparams": uint, "levels": [* level-node], "exprs": [+ expr-node],
  "name": lean4-name, "ty": uint,
}

lean4-inductive = {
  "type": "lean4/inductive",
  "uparams": uint, "levels": [* level-node], "exprs": [+ expr-node],
  "params": uint,
  "types": [+ {
    "name": lean4-name,
    "ty": uint, "indices": uint, "rec": uint, "reflexive": uint, "nested": uint,
    "ctors": [* { "name": lean4-name, "ty": uint, "fields": uint }],
  }],
  "recs": [+ {
    "uparams": uint, "ty": uint, "indices": uint, "motives": uint, "minors": uint, "k": uint,
    "rules": [* { "ctor": reference, "fields": uint, "rhs": uint }],
  }],
}

lean4-quot = {
  "type": "lean4/quot",
  "uparams": 0, "levels": [* level-node], "exprs": [+ expr-node],
  "consts": [4*4 { "uparams": uint, "ty": uint }],
}

lean4-name = [+ tstr / uint]
```

An opaque, an axiom, and each type and constructor of an inductive block MUST carry its full Lean
name, in `name`: its components from the root, each a text string or, for a numeric component, an
unsigned integer. These are the constants that Lean's kernel tells apart by name alone: it never
unfolds them, so two of them with the same type are two constants. A `lean4/def` and a theorem
carry no name, since Lean's kernel unfolds a definition to its value. The names of a block's types
and constructors MUST be distinct.

Note: `class LT (α : Type u) where lt : α → α → Prop` and `class LE (α : Type u) where le : α → α →
Prop` differ only in their names, `["LT"]` and `["LE"]`, and their constructors', `["LT", "mk"]`
and `["LE", "mk"]`. So they are two objects, and the goal `@LT = @LE` is not the goal
`@LT = @LT`. `def one := 1` and `def uno := 1` remain one object, as Lean proves `one = uno` by
`rfl`.

Every `ty`, `value` and `rhs` is the index of an expression in `exprs`. `hints` is Lean's
reducibility hint: `"opaque"`, `"abbrev"`, or the height of a regular definition. `rec`,
`reflexive` and `k` are 0 or 1, and with `nested` are as Lean's kernel computes them for the
block. Each rule's `ctor` is the reference (Section 4.2) of a constructor: one of the block's own,
or, for the recursor of a nested occurrence, one of the block that the occurrence names. Every
constant of an inductive block has the block's `uparams`. A recursor has the block's universe
parameters, or one more that comes first, at position 0, for the universe of its motive; its
`uparams` is its own count, and a `param` in its `ty` or a rule's `rhs` is a position among its
own universe parameters. `recs` lists each type's recursor in the order of `types`, then the
recursors of the nested occurrences in the order that Lean's kernel numbers them.

The `consts` of a `lean4/quot` are, in order, `Quot` with 1 universe parameter, `Quot.mk` with 1,
`Quot.lift` with 2 and `Quot.ind` with 1.

A definition's links are those of its references other than `self`. A definition MUST NOT have
a `goal` reference: it cites a theorem by value (Section 4.2), since Lean's kernel may reduce
through the proof. The goals that the cited proof itself cites are assumptions of the definition
(Section 7.4).

Note: Every declaration is safe: Lean's `partial` and `unsafe` declarations have no kernel form.
A definition whose value refers to itself is a recursor's application, as Lean's kernel requires.

### 4.5. Well-formedness

A kernel-form object is well-formed if:

1. its form is one of Section 4's, with exactly the keys that its CDDL gives, its table is
   canonical, and every index refers to an earlier node of the right kind;
2. every `param` is less than its `uparams`, and every reference to a constant passes as many
   levels as that constant has universe parameters, where the constant is in the same object or
   the cited object is at hand;
3. for a goal: its `spec` is a `lean4/expr`;
4. for a construction: its `term` is a `lean4/expr`, with the `uparams` of the goal it is checked
   against if that goal is in kernel form; and
5. for a definition: Section 4.4, with a `name` exactly where Section 4.4 requires one, no `goal`
   reference, and `self` references only to positions the definition has.

A `def` reference names a `lean4/def`, `lean4/opaque` or `lean4/axiom` definition; a `member`
reference a `lean4/inductive` or `lean4/quot` definition; a `goal` reference a goal; and a `value`
reference a construction and a goal. A node that has the linked object checks its kind.

## 5. The Built-in Table

Lean's kernel recognizes some constants by name: it computes with natural number literals through
`Nat` and its arithmetic, turns a string literal into `String.ofList` applied to a list of
`Char.ofNat` applications, reduces `Bool.true` decisions and `eagerReduce`, builds in `Quot`, and
strips `outParam`, `semiOutParam`, `optParam` and `autoParam` from the types of constructors.
Composition must therefore give those constants their Lean names, and gives every other constant
of a built-in's inductive block its Lean name too. These constants, the three axioms that an
accepted construction may rest on (Section 7.2), and the constants that identity unfolds
(Section 8.2), are the **built-ins**, listed with their roles in Appendix A.

The prelude of a language of `lean4` is its **built-in table**:

```cddl
lean4-builtins = {
  "type": "lean4/builtins",
  "table": [* builtin],
}

builtin = [name: tstr, role: "kernel" / "axiom" / "identity" / "block", reference]
```

The table is empty, for the base language, or has one entry for each built-in, in the order of
Appendix A, with its Lean name, its role and its reference (Section 4.2), a `def` or `member`
reference to an object in the base language. A table of any other length or order is not a
prelude of `lean4`.

The roles are `kernel` for a constant that Lean's kernel recognizes, `axiom` for an axiom,
`identity` for a constant that identity unfolds, and `block` for another constant of a built-in's
inductive block. Two entries may have the same reference only if both are `lean4/def`
definitions, whose declarations carry no name (Section 4.4), as those of `outParam` and
`semiOutParam` are. Composition names such a reference by the first entry that has it, which is as
sound as either, since Lean's kernel unfolds both to the same value.

Note: The table's references are links, so a language links to the built-ins' objects, and they
link to the base language. A node that fetches a language fetches every built-in it names.

## 6. Composition

Composition takes a construction `C`, the goal `G` it is checked against, and a **filling**,
which assigns to some cited goals a construction each, and leaves the others **open**. A filling
that leaves every cited goal open is **empty**. A filling is **closed** if it assigns a
construction to every goal that the objects involved cite.

### 6.1. Source Composition

Source composition forms the module that a release elaborates, from a source-form construction `C`,
a source-form goal `G`, and a filling. The objects involved are `C` and `G`, and, recursively, each
object that the `links` of an object involved name, and each construction that the filling
assigns to a cited goal involved. The module has one declaration for each of the following, where
`<name>` is a name (Section 3.5) and a line feed follows `:=`:

1. for `C`, and for each construction `c` cited by value as a construction of `g`,
   `def <name> : <spec> :=` and the construction's text, where `<name>` is that of
   the construction and `<spec>` is the text of `G`, or of `g`;
2. for each cited goal to which the filling assigns a construction,
   `def <name> : <spec> :=` and the text of that construction; and
3. for each cited goal that the filling leaves open, `axiom <name> : <spec>`.

A declaration **declares** its name, and **needs** the names of its text's references and of its
`<spec>`'s references. The module is the declarations, each followed by two line feeds, in the
following order: of the declarations not yet placed whose needs have all been placed, the next
is the one whose name is least in bytewise order.

Composition fails if an object involved is not well-formed or not in source form, if a goal
involved has another `language` or another `release`, or if the needs form a cycle.

### 6.2. Kernel Composition

Kernel composition forms an export from a kernel-form construction `C`, a goal `G`, the objects
that they reach, and a filling. It also forms an export from a kernel-form definition `D` and the
objects that it reaches, as below with `D` in place of `C`, involved as a definition, no `G`, and
the empty filling.
Each object involved contributes **declarations**:

| Object                                            | Declarations                                                    |
| ------------------------------------------------- | --------------------------------------------------------------- |
| `C`                                               | a definition of `G`'s type with `C`'s term as value             |
| a construction `c` cited by `["value", c, g]`     | a definition of `g`'s type with `c`'s term as value             |
| a cited goal that the filling assigns a construction | a definition of its type with that construction's term as value |
| a cited goal that the filling leaves open         | an axiom of its type                                            |
| a `lean4/def`, `lean4/opaque` or `lean4/axiom`    | the declaration it holds                                        |
| a `lean4/inductive`                               | its block, with each type, constructor and recursor             |
| a `lean4/quot`                                    | its four constants                                              |

The objects involved are `C` and `G`, and each object that a reference of an object involved
names, recursively, together with each construction that the filling assigns to a cited goal
involved. The references of a goal's `spec` are followed, as are those of the term of `C`, of a
construction cited by value, and of a construction that the filling assigns; those of a goal that
a `value` reference names are followed only as the goal of that construction. The references of
literals are followed like any other. A literal whose reference doesn't name its built-in, by the
names below, can't be composed.

Each constant is given a **name**:

- a built-in, its Lean name from the first entry of the built-in table that has its reference,
  in the table of the language of the release that checks the export (Section 7.2);
- `C` checked against `G`, and a construction `c` cited by `["value", c, g]`: the name `<c>.<g>`
  of two components, the names (Section 3.5) of the construction and of its goal, so that one
  construction of two goals is two constants;
- a cited goal, the name of its link, whether the filling assigns it a construction or leaves it
  open;
- the constant that a `def` declares, the name of its link;
- the constant that an `opaque` or `axiom` whose link has the name `<n>` declares, `<n>.<name>`:
  `<n>` followed by the components of its `name`;
- a member of a `lean4/inductive` or `lean4/quot` whose link has the name `<n>`, a name
  whose first component is `<n>`:

  | Member                                        | Name                   |
  | --------------------------------------------- | ---------------------- |
  | the type at index `t` of `types`              | `<n>.<name>`           |
  | a constructor of that type                    | `<n>.<name>`           |
  | the recursor of the type at index `t`         | `<n>.<name of t>.rec`  |
  | the `k`-th recursor of a nested occurrence    | `<n>.<name of 0>.rec_k` |
  | the constant at index `i` of a `lean4/quot`   | `<n>.i`                |

  where `<name>` is the components of the member's `name`, `i` is a numeric component and `k`
  counts from 1.

Note: The `<n>` in front keeps a name naming one declaration: two revisions of a library may
declare two different types named `Point`, and their objects' links differ. So the inductive `LT`
in an export is `<n>.LT`, its constructor `<n>.LT.mk` and its recursor `<n>.LT.rec`.

Note: A construction's declaration is fixed by its term and its goal, and both are in its name.
With the empty filling, every name therefore names the same declaration in every export, so a
checker can add the declarations of many exports to one environment, adding each name once.

The universe parameters of a declaration are named `u_0`, `u_1`, and so on, by position, except
that a recursor's extra universe parameter (Section 4.4) is named `u`, and those of the `Quot`
constants are named `u` and `v`.

Note: These are the names that Lean's kernel gives the recursors it generates: a recursor is `rec`
after its type's name, and the auxiliary recursors of nested occurrences are `rec_1`, `rec_2` and
so on after the first type's.

A block's recursors are written as Lean's kernel derives them under these names. Deriving them,
Lean's kernel **strips** the type of each variable it binds: while the type is `optParam A d`,
`autoParam A t`, `outParam A` or `semiOutParam A`, it becomes `A`. A definition whose reference
is that of one of these four built-ins has its name, whatever name the recursors were first
derived under. So composition MUST write a `lean4/inductive` with the domain of each of these
binders stripped, by the built-in names, and its table made canonical again (Section 4.1):

1. in a recursor's `ty`, the first `params + motives + minors + indices + 1` binders;
2. in the type of a motive, every binder;
3. in the type of a minor premise, every binder; and, where that binder's type, after its own
   binders, is an application of a motive (an induction hypothesis), every binder of that type;
4. in a rule's `rhs`, the first `params + motives + minors + fields` lambdas, and every lambda
   of each argument of the body that is a lambda (an induction hypothesis); and
5. in each of these domains that is the type of a motive or of a minor premise, the binders of
   items 2 and 3.

A block whose recursors Lean's kernel derived under the same names is unchanged. For example,
`def Flat {α : Sort u} (b : α) := α` has the reference of `optParam`. For
`inductive Flat.rel {b : α} : Flat b → Flat b → Prop`, Lean's kernel derives a recursor over
`x : α` where Lean first derived one over `x : Flat b`, and Lean's kernel rejects an export that
declares the second.

The declarations are **ordered**: of those not yet placed whose needs have all been placed, the
next is the one whose first name is least, comparing the texts of names (each component, a
numeric one in decimal, joined by `.`) in bytewise order. The definition of `C` is placed last;
in an export of `D`, no declaration is placed last. A
declaration **needs** the names of the constants that its expressions and its recursors' rules
name, and of the built-ins that its literals name; an inductive block or a `Quot` constant
doesn't need its own names. An inductive block is one declaration, whose names are those of its
members in order, and each `Quot` constant is a declaration of its own. A declaration that needs
its own name, such as a cited goal that the filling assigns a construction citing it, is a
cycle.

Composition fails if an object involved is not well-formed, or is missing, or has a `language`
other than the checking release's language and the base language; if `G` or `D` is in neither;
if a reference names an object of the wrong kind; or if the declarations refer to one another in
a cycle.

### 6.3. Export Lines

The export is a sequence of lines, each a JSON object [RFC8259] followed by a line feed, in the
format version 3.1.0 of [LEAN4EXPORT]: a `meta` line, then the lines of names, levels and
expressions, then a line for each declaration in order. Each JSON object has its keys in bytewise
order and no whitespace; a number is written in decimal; and a string escapes `"` as `\"`, `\` as
`\\`, U+000A as `\n`, U+000D as `\r`, and every other character below U+0020 as `\u00` followed by
two lowercase hexadecimal digits, and writes every other character as itself, in UTF-8. These are
the rules of Lean's own JSON writer.

The `meta` line is

```
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":G,"version":R}}}
```

where `R` is the release that checks the export (Section 7.2) and `G` the commit it was built
from.

Names, levels and expressions are numbered from their first use, separately, from 1 for names
and levels, whose 0 is the anonymous name and the level zero, and from 0 for expressions. Each is
written once, when first used, as one of:

| Item                                   | Line                                                         |
| -------------------------------------- | ------------------------------------------------------------ |
| the name `p` followed by the text `s`  | `{"in":k,"str":{"pre":p,"str":s}}`                           |
| the name `p` followed by the number `n` | `{"in":k,"num":{"i":n,"pre":p}}`                            |
| `["succ", l]`                          | `{"il":k,"succ":l}`                                          |
| `["max", a, b]`, `["imax", a, b]`      | `{"il":k,"max":[a,b]}`, `{"il":k,"imax":[a,b]}`              |
| `["param", i]`                         | `{"il":k,"param":n}`                                         |
| `["bvar", i]`                          | `{"bvar":i,"ie":k}`                                          |
| `["sort", l]`                          | `{"ie":k,"sort":l}`                                          |
| `["const", r, [l, …]]`                 | `{"const":{"name":n,"us":[l,…]},"ie":k}`                     |
| `["app", f, a]`                        | `{"app":{"arg":a,"fn":f},"ie":k}`                            |
| `["lam", t, b]`                        | `{"ie":k,"lam":{"binderInfo":"default","body":b,"name":x,"type":t}}` |
| `["forall", t, b]`                     | `{"forallE":{"binderInfo":"default","body":b,"name":x,"type":t},"ie":k}` |
| `["let", t, v, b]`                     | `{"ie":k,"letE":{"body":b,"name":x,"nondep":false,"type":t,"value":v}}` |
| `["nat", n, r]`, `["str", s, o, c]`   | `{"ie":k,"natVal":n}`, `{"ie":k,"strVal":s}` with `n` and `s` as strings |
| `["proj", r, i, e]`                    | `{"ie":k,"proj":{"idx":i,"struct":e,"typeName":n}}`          |

where `k` is the item's own number, each other letter the number of the name, level or
expression in its place, `n` in a `param` the name of that universe parameter, `n` in a `const`
or `proj` the name of the constant that `r` names, and `x` the name `x`. A line is the same item
as an earlier one, and is not written again, if it differs only in `k`.

Writing a declaration uses, in order: the names of the constants that it declares; then for each
of its **parts**, the names of the part's universe parameters, the levels of its table that the
part's roots reach, in table order, and the expressions that they reach, in table order; then the
names of the constructors that its recursors' rules name. An item uses the names and levels and
expressions in its line before itself. A `lean4/inductive` has one part for its types and
constructors, with the block's universe parameters, and one for each recursor, whose roots are its
`ty` and its rules' `rhs`, with its own. The declaration of a construction, or of a cited goal, has a part for
the goal's `spec` and, unless it is an axiom, one for the term, both with the goal's universe
parameters. Each `Quot` constant, and every other declaration, has one part, whose roots are
those of Section 4.1. The items of an export are those that writing its
declarations in order uses, each numbered when first used.

Each declaration's line is one of the following, with `[n, …]` its universe parameters' names, `t`
and `v` the numbers of its type and value, and every name by its number:

| Declaration                               | Line                                                     |
| ----------------------------------------- | -------------------------------------------------------- |
| `lean4/def`, `C`, a construction by value, a filled cited goal | `{"def":{"all":[c],"hints":H,"levelParams":[n,…],"name":c,"safety":"safe","type":t,"value":v}}` |
| `lean4/opaque`                            | `{"opaque":{"all":[c],"isUnsafe":false,"levelParams":[n,…],"name":c,"type":t,"value":v}}` |
| `lean4/axiom`, an open cited goal         | `{"axiom":{"isUnsafe":false,"levelParams":[n,…],"name":c,"type":t}}` |
| a `Quot` constant                         | `{"quot":{"kind":K,"levelParams":[n,…],"name":c,"type":t}}` |
| `lean4/inductive`                         | `{"inductive":{"ctors":[…],"recs":[…],"types":[…]}}`     |

`H` is `"opaque"`, `"abbrev"` or `{"regular":h}` for a `lean4/def`, and `{"regular":0}` for a
construction. `K` is `"type"`, `"ctor"`, `"lift"` or `"ind"`, for the constants in order. The
inductive block's lists hold, with `A` the names of its types and `P` its `params`:

- for each type, `{"all":A,"ctors":[…],"isRec":b,"isReflexive":b,"isUnsafe":false,"levelParams":[n,…],"name":c,"numIndices":i,"numNested":i,"numParams":P,"type":t}`,
  where `ctors` names its constructors;
- for each constructor, `{"cidx":j,"induct":c,"isUnsafe":false,"levelParams":[n,…],"name":c,"numFields":i,"numParams":P,"type":t}`,
  with `j` its index among its type's constructors and `induct` its type's name; and
- for each recursor, `{"all":A,"isUnsafe":false,"k":b,"levelParams":[n,…],"name":c,"numIndices":i,"numMinors":i,"numMotives":i,"numParams":P,"rules":[…],"type":t}`,
  where each rule is `{"ctor":c,"nfields":i,"rhs":e}`.

Here `b` is `true` for 1 and `false` for 0.

Note: The vectors of `vectors/lean4.json` give the SHA-256 of each export's bytes, and
`tools/lean4/exports.py` writes the exports out. An implementation that writes the same export
from the same objects agrees with every other, byte for byte, which lets a node cache a check by
the export's hash.

## 7. Acceptance

A construction `C` is **accepted** against a goal `G` if the conditions of this section hold for
the composition with the empty filling: every goal that `C` cites is an assumption. This is
satisfaction relative to its holes ([CORE], Section 7), and is what a checker decides. `C`
**satisfies** `G` if the conditions hold for a closed filling, each of whose constructions is
accepted against the goal it is assigned to. A node finds whether a goal is satisfied by checking
each construction once, against its own goal, and folding.

### 7.1. Source Constructions

A well-formed source-form construction `C`, with a filling, meets the conditions for a source-form
goal `G` if and only if, for the module `M` that source composition forms:

1. the release of `G`'s source, elaborating `M` as a file with no `import` command, so that it
   imports only Lean's prelude, and with every option at its default value, reports no error;
2. Lean's parser reads `M` as exactly its declarations, one command each, with each `<spec>` the
   type of its definition and each term its value. No spec or term may end its declaration and begin
   another command;
3. the kernel of that release accepts every declaration of `M`; and
4. the constant `<name>` of `C`'s declaration depends on no axiom other than `propext`,
   `Quot.sound`, `Classical.choice`, and the axioms `<name>` of the open cited
   goals, as Lean's `#print axioms` reports.

Note: An open cited goal is an assumption, as `sorry` is, but a named one: its name is its goal's
link, so the goals that a construction leaves open are exactly the goals it links to, each of
which can be solved on its own. `sorry` itself stays excluded by condition 4.

Note: Condition 4 excludes `sorryAx`, any axiom that a term or a cited construction declares, and
`Lean.ofReduceBool`, on which `native_decide` rests. Condition 2 means that a construction is one
definition, and cannot add a command such as `axiom` or `set_option` to the module.

### 7.2. Kernel Constructions

A well-formed kernel-form construction `C`, with a filling, meets the conditions for a kernel-form
goal `G` if and only if, for the export `X` that kernel composition forms:

1. Lean's kernel, at a release whose language is `G`'s, accepts every declaration of `X`, added in
   the order of `X`, and generates for each inductive block exactly the constructors and
   recursors that `X` declares for it; and
2. no `lean4/axiom` definition is involved in the composition other than the three axioms of the
   built-in table. The axioms of open cited goals are not `lean4/axiom` definitions.

A goal in the base language is checked by the kernel of any release, composed with the table of
that release's language: the base language names no built-in, and Lean's kernel needs their
names.

Note: The definition of `C` has `G`'s type, so condition 1 checks that `C`'s term has that type.
A cited goal's statement enters the export as an axiom, and condition 2 does not count it, since
the goal is closed, or not, on its own.

Note: `leanchecker --from-export` of release `4.35.0` adds declarations in an order of its own that
follows the constants an expression names, but not the built-ins that its literals name, so it
can add a declaration with a string literal before `String.ofList` and reject a satisfying export.
`tools/lean4/Check.lean` is the same check with the literal built-ins added first. With `--many`, it
checks several exports in one run and gives each the verdict it gets alone: a constant that an
earlier export added, the same, isn't added again.

Note: The axioms are structural: a node finds them in the objects involved, without Lean. A node
or a requester MAY allow fewer, for example refusing `Classical.choice` for constructive
mathematics, as a policy of its own.

Each release's kernel is a checker; a node chooses the ones it trusts ([CORE], Section 7). A node
MAY also check with another kernel, such as nanoda or lean4lean, another checker of the same
language. A node SHOULD record which kernel accepted each construction ([CORE], Section 4.5).

### 7.3. Across Forms

A kernel-form construction `C` satisfies a source-form goal `G` if and only if it satisfies the
kernel-form goal `K` whose `spec` is the elaborated type of `G` (Section 8.1). A source-form construction satisfies only a source-form goal
(Section 3.4).

### 7.4. Kernel Definitions

A well-formed kernel-form definition `D` is accepted ([CORE], Section 4) if and only if, for the
export `X` that kernel composition forms for `D`, in which every goal that the objects involved
cite is open, an assumption:

1. Lean's kernel, at a release whose language is `D`'s, or any release if `D` is in the base
   language, accepts every declaration of `X`, added in the order of `X`, and generates for each
   inductive block exactly the constructors and recursors that `X` declares for it; and
2. no `lean4/axiom` definition is involved in the composition, `D` included, other than the three
   axioms of the built-in table.

Note: Condition 2 means that a definition of a new axiom is never accepted, just as a
construction that involves one is never accepted (Section 7.2). The definitions of the built-in
table are accepted by the kernels of the releases whose language has that table, as their
exports show.

Note: A definition cites no goal itself, but a construction that it cites by value may, as the
proof that `String.ofList` reduces through cites its lemmas. Those goals are assumptions of the
definition, as a construction's cited goals are of the construction, and a node finds whether
they are satisfied as it does for any construction.

## 8. Identity

This section defines the identity function of this language ([REUSE], Section 2.2). Goals that
state the same type over the same constants share an identity hash, in either form, whatever the
names of their bound variables and universe parameters, however a source goal writes the type, and
whichever release elaborated it. Four notational definitions are also unfolded (Section 8.2).

### 8.1. The Elaborated Type

The **elaborated type** of a kernel-form goal is its `spec`.

The elaborated type of a source-form goal is the `lean4/expr` that Section 9 translates from the
type `T`, and the universe parameters `P`, of the definition `sha256_identity` that the goal's
release adds to its environment when it elaborates the module formed of the declarations of the
objects that the goal links to (Section 6.1), followed by

```
def sha256_identity : <spec> := sorry
```

Elaboration is as Section 7.1 elaborates a module, with the empty filling. Each name of the goal's
text is translated to the reference that its `links` hold for it.

A goal has no elaborated type if elaboration reports an error, for example because the `spec` is
not a type. Such a goal has no identity key, and its
identity hash is its content hash ([REUSE], Section 2.2).

### 8.2. Keys

The **key** of each level and expression of the elaborated type is the SHA-256 digest [FIPS180-4]
of the encoding, in the profile of [CORE], Section 2, of an array that this section gives for it.
The key of a level node is that of the node itself, with the key of each level it refers to in
place of its index. The key of an expression other than an application is that of:

| Expression node        | Array                                                  |
| ---------------------- | ------------------------------------------------------ |
| `["bvar", i]`          | `["bvar", i]`                                          |
| `["sort", l]`          | `["sort", key of l]`                                   |
| `["const", r, ls]`     | `["const", ref key of r, [key of each level of ls]]`   |
| `["lam", t, b]`        | `["lam", key of t, key of b]`                          |
| `["forall", t, b]`     | `["forall", key of t, key of b]`                       |
| `["let", t, v, b]`     | `["let", key of t, key of v, key of b]`                |
| `["nat", n, r]`        | `["nat", n]`                                           |
| `["str", s, o, c]`     | `["str", s]`                                           |
| `["proj", r, i, e]`    | `["proj", ref key of r, i, key of e]`                  |

The **ref key** of `["def", d]` or `["goal", g]` is the hash that `d` or `g` links to, as a byte
string; of `["value", c, g]` the hash that `c` links to; and of `["member", d, i]` the array of
the hash that `d` links to and `i`.

An application `e` is `f a1 ... an`, for some `n` of at least 1, where `f` is not an application.
Its key is:

1. if `f` is the built-in `Not` with no levels and `n` is 1: the key of `["forall", key of a1, F]`;
2. if `f` is the built-in `Ne` with one level `u` and `n` is 3: the key of `["forall", E, F]`,
   where `E` is the key of the application of the built-in `Eq` at `u` to `a1`, `a2` and `a3`;
3. if `f` is the built-in `GT.gt` with one level `u` and `n` is 4: the key of the application of
   the built-in `LT.lt` at `u` to `a1`, `a2`, `a4` and `a3`;
4. if `f` is the built-in `GE.ge` with one level `u` and `n` is 4: the key of the application of
   the built-in `LE.le` at `u` to `a1`, `a2`, `a4` and `a3`;
5. otherwise, the key of `["app", key of f a1 ... a(n-1), key of an]`, where
   `f a1 ... a(n-1)` is `f` if `n` is 1.

Here `F` is the key of the built-in `False`, and the key of each application is itself given by
these rules.

Note: Each of rules 1 to 4 replaces a definition of Lean's prelude, applied to all its arguments,
by its body: `¬ p` by `p → False`, `a ≠ b` by `a = b → False`, `a > b` by `b < a`, and `a ≥ b` by
`b ≤ a`. Both sides are the same type to the kernel. No other definition is unfolded.

### 8.3. Identity Key

The identity key of a goal with an elaborated type `T` is the encoding, in the profile of [CORE],
Section 2, where `language` is the goal's `language` link, of the array

```
["lean4/identity", language, uparams of T, key of T]
```

Its identity hash is the SHA-256 digest of its identity key, encoded as a hash ([REUSE],
Section 2.2).

Note: Computing the identity key of a kernel-form goal needs no Lean. That of a source-form goal
needs the goal's release, and the translation of Section 9.

## 9. Translation

This section defines how a declaration of Lean's kernel, in an environment that a release
elaborated, becomes kernel-form objects. It is how a node imports a library, and how Section 8.1
finds the elaborated type of a source-form goal. Two nodes that translate the same declaration
from the same environment make the same objects.

A declaration is translated after every declaration that it refers to, including a constructor
that a recursor's rule names:

1. A theorem `c : T := p` becomes a goal whose `spec` is `T` and a construction for it whose
   `term` is `p`.
2. A safe definition, opaque, axiom or inductive block becomes the definition of its kind, and the
   `Quot` declarations of the kernel become one `lean4/quot` definition. An opaque, an axiom, and
   each type and constructor of an inductive block carry their names in the environment. An
   inductive block's recursors are ordered as Section 4.4 requires, whatever order the
   environment lists them in.
3. Every expression is written as a canonical table (Section 4.1), its universe parameters by
   position, and every constant `n` as a reference: the reference of `n` in the built-in table, if
   it has one; `["self", i]` within its own block; `["def", d]` or `["member", d, i]` for the
   definition `d` that declares it; and for a theorem with goal `g` and construction `c`,
   `["goal", g]` within the type or value of a theorem, and `["value", c, g]` within a
   definition. A literal names its built-ins (Section 4.1) the same way, and a declaration with a
   literal is translated after them.
4. A partial or unsafe declaration, or one that refers to one, has no translation.
5. In the value of a theorem, each application of `sorryAx` to a type `T`, a flag `s` and
   further arguments `a1 ... ak` is a hole. When `T` is `∀ tag : Lean.Name, U`, `U` does not use
   `tag`, and `k` is at least 1, as for a `sorry` that Lean labels, `T` is `U` and the
   arguments are `a2 ... ak`. Let `xs` be every binder enclosing the application, outermost
   first. The hole is a goal whose `spec` is `T` under `xs`: a `λ` or `∀` binder becomes `∀`
   with its type, a `let` whose `nondep` is true (a `have`) becomes `∀` with its type too, and
   any other `let` stays a `let` with its type and value. It has the universe
   parameters of the theorem that it uses, in the theorem's order. The application becomes
   `["goal", g]` of that goal, at those parameters, applied to the binders of `xs` that became
   `∀` and then to the further arguments.

The environment is read from an export in the format version 3.1.0 of [LEAN4EXPORT]: its first
line is a `meta` line whose `format` has that `version`, and its other lines are those of
Section 6.3 and `{"ie":k,"mdata":{"data":d,"expr":e}}`, which is the expression `e`. A translator
MUST refuse an export of another version, and one with a kind of line, or a field, that these
don't have.

Note: A field that a translator ignored could be one that tells two declarations apart, and they
would become one object. Lean 4.38 writes version 3.2.0, whose inductive types have five fields
that version 3.1.0 doesn't, `hasEta` among them: whether its kernel identifies `x` with
`⟨x.1, x.2⟩`. An export of that version is translated in the family of
`spec/languages/lean4-facts.md`, whose definitions have a place for every such field.

Note: Rule 5 makes a `sorry` an open cited goal, so a proof with `sorry` in it is a construction
with holes, and two nodes that translate it make the same hole. In `vectors/lean4/Holes.lean`,
the `sorry` for `n + n = 2 * n` under the binder `n` becomes the goal of
`∀ n : Nat, n + n = 2 * n`, the goal of `two_mul_step`, which states it on its own. A theorem
whose value is `sorry` alone cites its own goal, so a filling that assigns that goal its own
construction is a cycle (Section 6.2).

Note: A hole keeps every hypothesis in scope, including those `T` doesn't use. In `split_hyp`,
the `sorry` for `p` under `hp : p` is the goal of `∀ p q : Prop, p → q → p`, which `keep_hyp`
states on its own. Without `hp` it would be `∀ p q : Prop, p`, which is false. In `split_let`, a
`let` keeps its value, so the hole is `keep_let`'s statement and not `∀ n m : Nat, m = n + 1`.
The hole is the goal that `revert`ing every hypothesis would leave.

Note: Rule 5 is the core's rule for holes ([CORE], Section 4.3): a proof step becomes a
hypothesis and a definition of data keeps its value. Lean marks most proof steps:
`have` is a `let` with `nondep` set, so in `two_steps` the second `sorry`'s hole is
`keep_two_steps`'s statement, `∀ p q : Prop, p ∧ q → p → q`, and doesn't carry the first `sorry`
as `hp`'s value. `lean4export` keeps `nondep` only with `--export-mdata`; without it every `have`
is a `let`, whose hole is still true but carries the step's proof. A proof written as
`let h : P := …` keeps its value the same way: a known gap, since telling it apart would need the
translator to infer that `P` is a proposition. A hypothesis that `clear` or `subst` removed still
encloses the `sorry` in the finished term, so its hole keeps it, where `revert` would not; the
extra hypothesis can't make a true goal false.

The language of a translation is computed from the built-ins, in one of two ways:

1. If a library already translated gives each built-in a reference, as the summary of the library
   that declares them does, those references make the table, and every declaration is translated
   in the language with that table.
2. Otherwise the environment declares every built-in. The built-ins, and every declaration they
   use, are translated first, in the base language with the empty table. Their references make the
   table, in the order of Appendix A, and so the language; every other declaration is then
   translated in that language, with those references.

Note: The built-in table's own references come from translating the release's own declarations
with these rules: nobody writes them down. A declaration that did not change between two releases
translates to the same objects, which is what lets a node share them across releases (Section 2).
For example, the built-ins of `4.35.0` translate in 0.1 s to 583 objects and the language A; those
of `4.37.0` to 572 objects and the language B, 538 of them the same.

## 10. Programs

A **program** is a construction of a **program goal**: a goal that states which operations a
machine may request and a property that every run of it satisfies. A program goal is a goal of this
family like any other, so a program is checked as a proof is, by Lean's kernel. This section fixes
the library that program goals are built from (10.1), how a runner reads a goal's uses (10.2), how
data maps to Lean terms (10.3), how a runner finds a machine's next action (10.4), and how a
program goal splits into a proof goal and a program that cites it (10.5). How a
program is run is the subject of `effects/v1` [EFFECTS-V1].

### 10.1. The Library

The library is these declarations:

```lean
inductive Data where
  | uint  (n : Nat)
  | bytes (b : List UInt8)
  | text  (s : String)
  | array (xs : List Data)
  | map   (kvs : List (String × Data))

inductive Action where
  | request (signature : String) (operation : String) (args : Data)
  | halt    (result : Data)

inductive Event where
  | requested (signature : String) (operation : String) (args : Data)
  | answered  (response : Data)
  | halted    (result : Data)

def Action.event : Action → Event
  | .request s o a => .requested s o a
  | .halt r        => .halted r

structure Machine where
  State  : Type
  start  : Data → State × Action
  resume : State → Data → State × Action

inductive Machine.Reached (m : Machine) (input : Data) :
    List Event → m.State → Action → Prop where
  | start : Reached m input [(m.start input).2.event] (m.start input).1 (m.start input).2
  | resume {t s u o x} (r : Data) :
      Reached m input t s (.request u o x) →
      Reached m input (t ++ [.answered r, (m.resume s r).2.event])
        (m.resume s r).1 (m.resume s r).2

def Machine.Trace (m : Machine) (input : Data) (t : List Event) : Prop :=
  t = [] ∨ (∃ s a, m.Reached input t s a) ∨
  (∃ t₀ s u o x r, m.Reached input t₀ s (.request u o x) ∧ t = t₀ ++ [.answered r])

def Permits : List (String × List String) → String → String → Prop
  | [],              _, _ => False
  | (s, ops) :: uses, t, o => (s = t ∧ o ∈ ops) ∨ Permits uses t o

def Allowed (uses : List (String × List String)) (t : List Event) : Prop :=
  ∀ s o a, Event.requested s o a ∈ t → Permits uses s o

def Goal (uses : List (String × List String)) (property : Data → List Event → Prop) : Type 1 :=
  { m : Machine // ∀ input t, m.Trace input t → Allowed uses t ∧ property input t }
```

A request names its operation by an effect signature's content hash, in text form ([CORE],
Section 3), and the operation's name in that signature: `.request http "get" args`, where `http` is
the content hash of the `http` signature ([SIGNATURES]). `Goal uses P` is the type of the machines
each of whose traces, for every input, requests only what `uses` permits and satisfies `P`.

In a language `L` of this family, a name below, such as `Data.uint` or `Machine.start`, stands
for the reference (Section 4.2) that translating these declarations (Section 9) in `L` gives it:
they are elaborated by a release of `L`, over Lean's prelude alone. So do `UInt8`, `UInt8.ofNat`,
`Prod`, `Prod.mk`, `Prod.fst`, `Prod.snd` and `Subtype.mk`, which are Lean's own, and the
built-ins, which have the references of `L`'s table. `vectors/lean4.json` gives each reference in the language of
`4.35.0` under `programs`, `library`.

Note: The declarations are [EFFECTS], Section 5, in Lean. `Machine.Trace m input t` holds exactly
when `t` is a trace of `m` for `input`.

### 10.2. Program Goals

The **program goal** of a list of uses and a property `P`, a `lean4/expr` with `uparams` 0 whose
type is `Data → List Event → Prop`, is the goal in `L` whose `spec` is the `lean4/expr`, with
`uparams` 0, of

```
@Goal U P
U  = @List.cons.{0} T U0 (… (@List.nil.{0} T))
Ui = @Prod.mk.{0,0} String (@List.{0} String) "s" O
O  = @List.cons.{0} String "o0" (… (@List.nil.{0} String))
T  = @Prod.{0,0} String (@List.{0} String)
```

where the use `Ui` names the signature whose content hash is `s` and its operations `o0`, …, each
a string literal (Section 4.1), in their order. The table is canonical (Section 4.1).

A runner MUST read a goal's **uses** as the list of uses whose program goal, with some property, is
exactly that goal, and MUST refuse a goal that is the program goal of none as no program goal. The
reader needs only the references of `Goal`, `List.cons`, `List.nil` and `Prod.mk`, and no Lean.

| Goal                                                     | Uses                  |
| -------------------------------------------------------- | --------------------- |
| `Goal [("bafyreiav5smc3…", ["get"])] Ensures`             | `http`: `get`         |
| `Goal [] EnsuresDouble`                                  | none: a pure program  |
| `Goal [(http, ["get"])] Ensures`, `http` a definition    | refused: not literal  |
| the goal of `tracker_fails`                              | refused: not `Goal`   |

The third is the same type as the first to Lean, which unfolds `http`, but its uses can't be read
without unfolding it, so it isn't a program goal.

Note: `vectors/lean4.json` gives these four goals, from `vectors/lean4/Programs.lean`, under
`programs`, `goals`. The HTTP getter's goal states that every run is a prefix of
`[GET url, answered r, halted r]`. The construction `⟨getter, getter_ok⟩` is accepted against it.
The same term with `tracker`, which requests a tracker's URL first, in place of `getter`, is
refused, and the theorem `tracker_fails` shows that no proof pairs with the tracker: comparing its
requests with a grant would not have caught it, since it requests only `get` of `http`. `double`
is accepted against `Goal [] EnsuresDouble`.

### 10.3. Data

The expression `⌜d⌝` of a datum `d` ([EFFECTS], Section 1.3) is:

| Datum                          | `⌜d⌝`                                                                  |
| ------------------------------ | ---------------------------------------------------------------------- |
| the unsigned integer `n`       | `Data.uint n`, with `n` a `nat` literal                                |
| the byte string `b0 … bk`      | `Data.bytes [UInt8.ofNat b0, …, UInt8.ofNat bk]`, each `bi` a `nat` literal |
| the text string `s`            | `Data.text "s"`, a `str` literal                                       |
| the array `x0 … xk`            | `Data.array [⌜x0⌝, …, ⌜xk⌝]`                                          |
| the map of `ki` to `vi`        | `Data.map [@Prod.mk.{0,0} String Data "k0" ⌜v0⌝, …]`, in the map's key order |

where each list `[a0, …, ak]` of elements of type `T` is
`@List.cons.{0} T a0 (… (@List.nil.{0} T))`, with `T` `UInt8`, `Data` or
`@Prod.{0,0} String Data`. The expression of an action is `Action.request "s" "o" ⌜args⌝` for a
request of the operation `o` of the signature whose content hash is `s`, and `Action.halt ⌜r⌝` for
a halt with result `r`.

A value of type `Data` **represents** `d` if it is definitionally equal to `⌜d⌝`. Two different
data have expressions that are not definitionally equal, since constructors are injective and
literals are distinct, so representation is a bijection between data and the values that
represent data. A value such as `Data.uint (2^64)`, or a map whose keys are out of order,
represents no datum.

Note: A trace's responses range over every value of `Data` (Section 10.1), so a proof about a
machine also covers values that represent no datum, which no runner sends.

### 10.4. Steps

The **machine** of a program is `m` if its term is `@Subtype.mk.{u} T P m h`, a `const` of the
reference of `Subtype.mk` applied to four arguments, for any `u`, `T`, `P` and `h`. A runner MUST
read a program's machine this way, and MUST refuse a program whose term has no such form, without
unfolding any constant. Started with the input `d` and resumed with the responses `r1 … rk` in turn,
its next action is the action `a` for which the goal in `L`

```
@Eq.{1} Action (@Prod.snd.{0,0} (Machine.State m) Action pk) ⌜a⌝
p0 = Machine.start m ⌜d⌝
pj = Machine.resume m (@Prod.fst.{0,0} (Machine.State m) Action p(j-1)) ⌜rj⌝
```

is accepted with the construction `@Eq.refl.{1} Action ⌜a⌝` (Section 7.2). At most one action is
(Section 10.3), so a step is deterministic. A node MAY compute it by any means, such as code that
the release compiles, but the action it takes MUST be that `a`. If there is none, the step has no
action, and the run stops there.

| Step goal                                          | Lean 4.35.0's kernel |
| -------------------------------------------------- | -------------------- |
| getter, started: `GET https://example.com/`        | accepted             |
| getter, resumed with a response: halt with it      | accepted             |
| tracker, started: `GET https://tracker.example/ping` | accepted           |
| getter, started: `GET https://tracker.example/ping`  | rejected           |

Note: `vectors/lean4.json` gives these step goals under `programs`, `steps`, and each as a
composition of the same name, with Lean's verdict.

| Program                                     | Machine     |
| ------------------------------------------- | ----------- |
| `⟨getter, getter_ok⟩`                        | `getter`    |
| `⟨double, double_ok⟩`                        | `double`    |
| `⟨tracker, getter_ok⟩`, which Lean refuses   | `tracker`   |
| `tracker_fails`, a theorem                   | refused     |

Note: `vectors/lean4.json` gives these under `programs`, `machines`. Reading the machine doesn't
check the program: the third is read, and a runner refuses it because its checker does
([EFFECTS-V1], Section 8.1). Without the reference of `Subtype.mk`, a runner could not tell `⟨m, h⟩`
from `f T P m h` for some other `f` of the same type, whose value need not involve `m` at all.

### 10.5. Splits

A node that has a machine for a program goal can split the goal into a proof goal and a program
that cites it, and solve the proof goal as it solves any goal. For the program goal `G` whose `spec`
is `@Goal U P` (Section 10.2) and a machine `m`, a `lean4/expr` with `uparams` 0, the
**obligation** `O(G, m)` is the goal in `L` whose `spec` is the `lean4/expr`, with `uparams` 0, of

```
∀ input : Data, ∀ t : @List.{0} Event,
  Machine.Trace m input t → And (Allowed U t) (P input t)
```

and the **sketch** `S(G, m)` is the construction whose `term` is the `lean4/expr`, with `uparams`
0, of

```
@Subtype.mk.{2} Machine (fun m' => ∀ input t, Machine.Trace m' input t → And (Allowed U t) (P input t))
  m (goal O(G, m))
```

where `goal O(G, m)` is the `const` whose reference is `["goal", h]` (Section 4.2), `h` the content
hash of `O(G, m)`, and each `∀` and `fun` is a `forall` or `lam` node, with the binder types of the
first. A split MUST refuse a goal that is no program goal. A node need not split a program goal to
solve it, and a construction of `G` need not be a sketch.

`S(G, m)` is accepted against `G` with `O(G, m)` as an assumption, because the body of `Goal` is
the predicate of the sketch, with `U` and `P` put in. Its machine (Section 10.4) is `m`. The split
is a function of `G` and `m` alone, so every node that splits `G` by `m` cites the same
obligation, with the same content hash, and finds a proof of it by lookup if any node holds one.

| Program goal                                   | Machine   | Obligation              | Sketch                      |
| ---------------------------------------------- | --------- | ----------------------- | --------------------------- |
| `Goal [("bafyreiav5smc3…", ["get"])] Ensures`   | `getter`  | the goal of `getter_ok` | `⟨getter, getter_ok⟩`        |
| `Goal [] EnsuresDouble`                        | `double`  | the goal of `double_ok` | `⟨double, double_ok⟩`        |
| `Goal [("bafyreiav5smc3…", ["get"])] Ensures`   | `tracker` | a goal with no proof    | `⟨tracker, h⟩`, never closed |
| `Goal [(http, ["get"])] Ensures`, `http` a definition | `getter` | refused          | refused                     |

Note: `vectors/lean4.json` gives these under `programs`, `splits`. The first two sketches are the
programs of the compositions that Lean's kernel accepts, holes and all. The tracker's obligation is
formed, since splitting checks nothing; `tracker_fails` shows it has no proof.

## 11. Security Considerations

**Elaboration runs code.** Elaborating source runs tactics, macros and other metaprograms that the
text contains or invokes, and translating a library elaborates it. A node should elaborate in a
sandbox with no network access and no access to its own data, and with bounds on time and memory.

**Trust in the elaborator.** Lean's elaborator is large, and turning source into kernel form is a
translation that no kernel confirms ([CORE], Section 7). A node that relies on another node's
translation, for example that a kernel-form goal says what a library's source says, trusts that
node. A node that relies on the name of a constant translates the library itself.

**Trust in the kernel.** A node should accept a construction only on the verdict of a kernel,
preferably Lean's own, and should record which kernel accepted each construction ([CORE],
Section 11).

**Cited goals.** A construction accepted with the goals it cites as assumptions is no stronger
than those goals. A node should rely on it only once each of them is satisfied, and should reopen
what rests on a goal whose only construction is refused.

**Axioms.** An accepted construction may rest only on the axioms of Section 7.2. A node that
permits fewer may impose its own policy, but then rejects constructions that satisfy their goals.

**Steps.** A node that computes a step with compiled code trusts the compiler and the code that the
release runs, as well as the kernel. One that checks the step's goal (Section 10.4) trusts the
kernel alone.

**Size.** A node may bound the size of an export and the time of a check, and refuse a
construction beyond its bounds.

## 12. References

### 12.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[EFFECTS]
: "Cronch Federation Protocol: Effects (`effects`)", version 1, `spec/languages/effects.md`.

[EFFECTS-V1]
: "Cronch Federation Protocol: Effectful Programs (`effects/v1`)", version 1, `spec/effects-v1.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[LEAN]
: The Lean 4 releases, <https://github.com/leanprover/lean4/releases>.

[LEAN4EXPORT]
: The exporter of Lean 4 environments, and its format, <https://github.com/leanprover/lean4export>.

[REUSE]
: "Cronch Federation Protocol: Reuse of Equivalent Goals (`reuse/v1`)", version 1,
  `spec/reuse-v1.md`.

[SIGNATURES]
: "Cronch Federation Protocol: Common Effect Signatures", `spec/signatures.md`.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3629]
: Yergeau, F., "UTF-8, a transformation format of ISO 10646", STD 63, RFC 3629, November 2003,
  <https://www.rfc-editor.org/info/rfc3629>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8259]
: Bray, T., Ed., "The JavaScript Object Notation (JSON) Data Interchange Format", STD 90,
  RFC 8259, December 2017, <https://www.rfc-editor.org/info/rfc8259>.

## Appendix A. The Built-ins

The built-ins, in the order of every non-empty built-in table (Section 5), with their roles. A
language's table gives each its reference; the vectors of `vectors/lean4.json` give the tables of
the languages A and B of Section 2, with the objects that the references name.

| Lean name | Role |
| --------- | ---- |
| `Nat` | kernel |
| `Nat.zero` | kernel |
| `Nat.succ` | kernel |
| `Nat.add` | kernel |
| `Nat.sub` | kernel |
| `Nat.mul` | kernel |
| `Nat.pow` | kernel |
| `Nat.gcd` | kernel |
| `Nat.div` | kernel |
| `Nat.mod` | kernel |
| `Nat.beq` | kernel |
| `Nat.ble` | kernel |
| `Nat.land` | kernel |
| `Nat.lor` | kernel |
| `Nat.xor` | kernel |
| `Nat.shiftLeft` | kernel |
| `Nat.shiftRight` | kernel |
| `String` | kernel |
| `String.ofList` | kernel |
| `Char` | kernel |
| `Char.ofNat` | kernel |
| `List` | kernel |
| `List.nil` | kernel |
| `List.cons` | kernel |
| `Bool` | kernel |
| `Bool.true` | kernel |
| `eagerReduce` | kernel |
| `Eq` | kernel |
| `Quot` | kernel |
| `Quot.mk` | kernel |
| `Quot.lift` | kernel |
| `Quot.ind` | kernel |
| `outParam` | kernel |
| `semiOutParam` | kernel |
| `optParam` | kernel |
| `autoParam` | kernel |
| `propext` | axiom |
| `Quot.sound` | axiom |
| `Classical.choice` | axiom |
| `Not` | identity |
| `Ne` | identity |
| `GT.gt` | identity |
| `LT.lt` | identity |
| `GE.ge` | identity |
| `LE.le` | identity |
| `False` | identity |
| `Bool.false` | block |
| `Bool.rec` | block |
| `Char.mk` | block |
| `Char.rec` | block |
| `Eq.rec` | block |
| `Eq.refl` | block |
| `False.rec` | block |
| `List.rec` | block |
| `Nat.rec` | block |
| `String.ofByteArray` | block |
| `String.rec` | block |
