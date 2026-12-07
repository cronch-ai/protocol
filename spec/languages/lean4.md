# Cronch Federation Protocol: Lean 4 (`lean4`)

**Version:** 2\
**Status:** Draft

## Abstract

This document defines `lean4`, the language definition ([CORE], Section 7) under which goals are
types of Lean 4 and constructions are their terms: a goal that is a proposition is constructed by a
proof, and a goal that is a type of data by a program. A goal, a construction or a definition is
in one of two forms ([CORE], Section 7.1): **source**, Lean text and the release of Lean that
elaborates it, or **kernel**, a declaration or expression of Lean's kernel in which every constant
is named by the content hash of the object that declares it. Kernel form needs no elaborator, so
any declaration of any Lean library can be an object, and a construction is checked by Lean's
kernel on an export of exactly what it uses. A version of this language fixes the kernel's rules,
and holds across every release of Lean whose kernel implements them, so that objects and identity
hashes are shared across releases.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

Version 2 of this document replaces version 1, under which a `spec_lang` named a release of Lean
and every object was source. An object under version 1 is not an object of this version; a node
that holds one re-states it under this version.

## 1. Introduction

### 1.1. Scope

This document specifies the three things that [CORE], Section 7, requires of a language
definition: the encoding of specifications, terms and definitions (Sections 3 and 4), composition
(Section 6) and acceptance (Section 7). It also defines an identity function for `reuse/v1`
(Section 8), and the translation by which a node turns a declaration that Lean elaborated into
kernel form (Section 9).

How a node produces terms, by tactics, search or a model, is outside the scope of this document,
as is the choice of checker ([CORE], Section 4.1).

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
: The way a kernel-form expression names a constant: by an object's content hash, or within its
  own object (Section 4.2).

Lemma
: A construction that a kernel-form expression cites by its statement (Section 4.2).

Built-in
: A constant that Lean's kernel recognizes by its name, or that this document names, listed in
  the version's built-in table (Section 5).

Export
: The input of Lean's kernel that composition forms, in the format of `lean4export`
  [LEAN4EXPORT] (Section 6.2).

Well-formed
: Of an object: meeting every requirement of Sections 3 and 4. Only well-formed objects are
  composed or checked.

## 2. Identifier and Versions

The `spec_lang` of a goal or definition in this language is `lean4@` followed by a version of this
language, a positive integer in decimal without leading zeros. This document defines versions 1
and 2: `"lean4@1"` and `"lean4@2"`.

A version fixes:

1. the kernel form (Section 4);
2. the built-in table (Section 5);
3. the axioms that an accepted construction may rest on (Section 7.2); and
4. the **releases** of Lean whose kernels implement it, which check its exports (Section 7.2).

| Version | Releases     | Commit                                     | Built-in table |
| ------- | ------------ | ------------------------------------------ | -------------- |
| 1       | `4.35.0`     | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | Appendix A     |
| 2       | `4.37.0-rc1` | `0b77e12952ad39077d80d8bd6b66d601f225c321` | Appendix B     |

The two versions have the same kernel form and axioms. They differ in their tables and in their
kernels: release `4.37.0-rc1` translates 8 of the 57 built-ins to other objects (`Nat.gcd`, say,
since a declaration it depends on changed), and its kernel accepts the export of
`vectors/lean4/EtaPartial.lean`, which the kernel of `4.35.0` refuses.

A later revision of this document adds a release `R` to a version `V` if and only if both hold:

1. **Same table:** translating `R`'s declarations of the built-ins (Section 9) gives each entry of
   `V`'s table its reference; and
2. **Same verdicts:** `R`'s kernel accepts and refuses the same exports as the releases that `V`
   lists. A change to the type checker between the two releases' kernels comes with an acceptance
   vector that shows it.

Otherwise `R` needs a new version. If `R`'s kernel accepts an export that `V`'s releases refuse,
the new version accepts more than `V`, which only a person decides. If it refuses an export that
`V`'s releases accept, `V`'s kernel may be unsound, and the objects that `V` accepted are checked
again before `R` is used. `tools/lean4/check_release.py` performs both checks for a candidate
release. A change to items 1 or 3 also needs a new version.

Note: The elaborator and the prelude of Lean change with nearly every release, and its kernel
rarely. A source object names its own release (Section 3), and a kernel object depends on no
release at all. A declaration whose kernel form is the same in two releases of one version is one
object, so importing a library after such a release shares every declaration that did not change.
An object's `spec_lang` is part of its content, so no object is shared between two versions.

## 3. Source Form

### 3.1. Encoding

A source-form `spec` or `term` is a typed form ([CORE], Section 7.1):

```cddl
lean4-source = {
  "type": "lean4/source",
  "release": tstr,
  "text": tstr,
}
```

`release`
: The release that elaborates the text. It MUST be a release that the version lists.

`text`
: Lean text (Section 3.2).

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
`def t : <spec> := …`: a proposition, such as the statement of a theorem, or a type of data, such
as `{ f : List Nat → List Nat // ∀ l, (f l).length = l.length }`.

Its text may cite constructions, by the names of Section 3.5, and MUST NOT refer to a hole. The
digests of its citations (Section 3.6) MUST be exactly those of the hashes in the goal's
`context`, and each MUST be the content hash of a source-form construction. A goal thereby states a
property of a construction, or asks for the value of a program at an input:

```
{ y : Nat // y = sha256_<digest> 41 }
```

### 3.4. Constructions

A source-form construction's text is a single term of its goal's type, as it is written after `:=`
in `def t : <spec> := <term>`: a proof, or a program. It may be a tactic block, such as
`by simp`. Its goal MUST be in source form.

Every hole of a construction MUST have the `spec_lang` of the construction's goal, and MUST be a
well-formed source-form goal. The text's references (Section 3.6) MUST name exactly the holes in
`holes` and the constructions in `deps`, and each construction in `deps` MUST be in source form.

Note: A source-form object cites only source-form constructions, since elaboration over the
prelude cannot see a kernel object. A kernel-form construction may satisfy a source-form goal
(Section 7.3).

### 3.5. Names

The digest of a content hash is its 32 bytes after the multihash code and length ([CORE],
Section 3.2), written as 64 lowercase hexadecimal digits.

- A construction is cited by the name `sha256_` followed by the digest of its content hash.
- A hole is referred to by the name `hole_sha256_` followed by the digest of its goal's content
  hash.

Note: The prefix `hole_` keeps a hole apart from a citation.

### 3.6. References

The references of a text are found in its bytes, encoded in UTF-8 [RFC3629], with no Lean
toolchain. Each occurrence of the bytes `sha256_` in it is a reference:

- a reference to a hole if the five bytes before it are `hole_`, and
- a citation otherwise.

The 64 bytes after each occurrence MUST be lowercase hexadecimal digits, and are the digest that
it refers to. A text refers to a hole whose goal has that digest, or cites the construction whose
content hash has it. A text may refer to a hole, or cite a construction, more than once.

Note: An occurrence inside a Lean comment or string literal is a reference too. This keeps the
rule independent of Lean's syntax, at the cost of refusing a term that mentions a name it does
not use.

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
| `["nat", n]`               | the natural number literal whose decimal text is `n`      |
| `["str", s]`               | the string literal `s`                                    |
| `["proj", r, i, e]`        | field `i` of `e`, whose type is the structure `r` names   |

Each `l`, `a`, `b` or `i` in a level node, and each level in an expression node, is the index of
a level in `levels`; each `f`, `a`, `t`, `v`, `b` or `e` in an expression node is the index of an
expression in `exprs`. `i` in `bvar`, `param` and `proj` is an unsigned integer. `n` is a text
string of decimal digits with no leading zero, other than `"0"`. `s` is a text string. `r` is a
reference (Section 4.2).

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

| Reference          | Names                                                                      |
| ------------------ | -------------------------------------------------------------------------- |
| `["def", h]`       | the constant that the definition `h` declares (`def`, `opaque` or `axiom`) |
| `["member", h, i]` | the constant at position `i` of the definition `h` (`inductive` or `quot`) |
| `["self", i]`      | the constant at position `i` of this definition                            |
| `["lemma", h]`     | the construction `h`, by its statement                                     |
| `["value", h]`     | the construction `h`, by its value                                         |
| `["hole", h]`      | the hole whose goal is `h`                                                 |

Each `h` is a hash ([CORE], Section 3.2), and each `i` an unsigned integer. The positions of a
`lean4/inductive` definition are its types, then the constructors of each type in order, then its
recursors; those of `lean4/quot` are `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`.

A lemma contributes only its statement to a composition, and a construction cited by value
contributes its term too (Section 6.2). Either is sound: a lemma's own construction shows that
its statement holds. A term cites by value only what Lean's kernel must reduce through, such as
a program whose value a goal asks for, or a proof that a definition by well-founded recursion
reduces through.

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
  "ty": uint, "value": uint,
}

lean4-axiom = {
  "type": "lean4/axiom",
  "uparams": uint, "levels": [* level-node], "exprs": [+ expr-node],
  "ty": uint,
}

lean4-inductive = {
  "type": "lean4/inductive",
  "uparams": uint, "levels": [* level-node], "exprs": [+ expr-node],
  "params": uint,
  "types": [+ {
    "ty": uint, "indices": uint, "rec": uint, "reflexive": uint, "nested": uint,
    "ctors": [* { "ty": uint, "fields": uint }],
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
```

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

A definition's `context` MUST hold exactly the content hashes in its references other than
`self` (Section 4.5). A definition MUST NOT refer to a hole.

Note: Every declaration is safe: Lean's `partial` and `unsafe` declarations have no kernel form.
A definition whose value refers to itself is a recursor's application, as Lean's kernel requires.

### 4.5. Well-formedness

A kernel-form object is well-formed if:

1. its form is one of Section 4's, with exactly the keys that its CDDL gives, its table is
   canonical, and every index refers to an earlier node of the right kind;
2. every `param` is less than its `uparams`, and every reference to a constant passes as many
   levels as that constant has universe parameters, where the constant is in the same object or
   the cited object is at hand;
3. for a goal: its `spec` is a `lean4/expr`, and its `context` holds exactly the content hashes of
   its references, none of which is a `hole`;
4. for a construction: its goal is in kernel or source form, its `term` is a `lean4/expr` with the
   goal's `uparams` if the goal is in kernel form, its `holes` are exactly the goals of its `hole`
   references, and its `deps` hold exactly the content hashes of its other references; and
5. for a definition: Section 4.4, and `self` references only to positions the definition has.

A `def` reference names a `lean4/def`, `lean4/opaque` or `lean4/axiom` definition; a `member`
reference a `lean4/inductive` or `lean4/quot` definition; and a `lemma` or `value` reference a
construction. A node that has the cited object checks its kind.

## 5. The Built-in Table

Lean's kernel recognizes some constants by name: it computes with natural number literals through
`Nat` and its arithmetic, turns a string literal into `String.ofList` applied to a list of
`Char.ofNat` applications, reduces `Bool.true` decisions and `eagerReduce`, builds in `Quot`, and
strips `outParam`, `semiOutParam`, `optParam` and `autoParam` from the types of constructors.
Composition must therefore give those constants their Lean names, and gives every other constant
of a built-in's inductive block its Lean name too. The **built-in table** of a version lists, for each such constant, its
Lean name and its reference (Section 4.2) in kernel form. It also lists the three axioms that an
accepted construction may rest on (Section 7.2), and the constants that identity unfolds
(Section 8.2).

Each entry of the table has a role: `kernel` for a constant that Lean's kernel recognizes,
`axiom` for an axiom, `identity` for a constant that identity unfolds, and `block` for another
constant of a built-in's inductive block. Two entries may have the same reference: their
declarations are the same once names are left out, as those of `outParam` and `semiOutParam` are.
Composition names such a reference by the first entry that has it, which is as sound as either,
since Lean's kernel treats them alike.

The built-in table of version 1 is in Appendix A, and that of version 2 in Appendix B. Their
references are those of the declarations of release `4.35.0` and of release `4.37.0-rc1`,
respectively, translated by Section 9 under that version.

## 6. Composition

### 6.1. Source Composition

Source composition forms the module that a release elaborates, from a source-form construction `C`
whose goal is in source form, the cited constructions, and a filling, as in version 1 of this
document. The **cited** constructions are those in the `deps` of `C`, of a construction in the
filling, or of a cited construction, and those in the `context` of the goal of any of these
constructions or of a hole, recursively; each MUST be in source form. The module has one
declaration for each of the following, where `<digest>` is a digest (Section 3.5) and a line feed
follows `:=`:

1. for `C` and for each cited construction, `def sha256_<digest> : <spec> :=` and the
   construction's text, where `<digest>` is that of the construction's content hash and `<spec>`
   is the text of its goal;
2. for each goal that is a hole of `C`, of a construction in the filling or of a cited
   construction, `def hole_sha256_<digest> : <spec> :=` and the text of the construction that the
   filling assigns to it.

A declaration **declares** its name, and **needs** the names of its text's references and of its
`<spec>`'s citations. The module is the declarations, each followed by two line feeds, in the
following order: of the declarations not yet placed whose needs have all been placed, the next
is the one whose name is least in bytewise order.

Composition fails if an object involved is not well-formed or not in source form, if its goal has
another `spec_lang` or another `release`, if the filling assigns to a goal a construction for
another goal or lacks one for a hole, or if the needs form a cycle.

Source composition **with open holes** is the same, except that a filling may leave a hole
**open** by assigning it no construction, and composition does not fail for it. Each goal that is
an open hole has, in place of the declaration of item 2, `axiom hole_sha256_<digest> : <spec>`,
which needs the names of its `<spec>`'s citations. Where the filling leaves no hole open, it forms
exactly the module that source composition forms.

### 6.2. Kernel Composition

Kernel composition forms an export from a kernel-form construction `C`, the objects that it
reaches, and a filling. It also forms an export from a kernel-form definition `D` and the objects
that it reaches, as below with `D` in place of `C`, involved as a definition. Each object involved
contributes **declarations**:

| Object                                            | Declarations                                                    |
| ------------------------------------------------- | --------------------------------------------------------------- |
| `C`                                               | a definition of `C`'s goal type with `C`'s term as value        |
| a construction cited by `value`, or filling a hole | a definition of its goal's type with its term as value          |
| a construction cited as a `lemma`                 | an axiom of its goal's type                                     |
| a goal that is an open hole                       | an axiom of its type                                            |
| a `lean4/def`, `lean4/opaque` or `lean4/axiom`    | the declaration it holds                                        |
| a `lean4/inductive`                               | its block, with each type, constructor and recursor             |
| a `lean4/quot`                                    | its four constants                                              |

The objects involved are `C`, and each object that a reference of an object involved names,
recursively, where a `hole` reference names the construction that the filling assigns to it, or,
with open holes, the hole's goal if the filling assigns it none; the references of a lemma's goal
and of an open hole's goal are followed, and those of a lemma's term are not. An object whose
table has a `nat` node also involves the built-in `Nat`, and one whose table has a `str` node
the built-ins `String.ofList` and `Char.ofNat`, since Lean's kernel unfolds literals to them. A construction is
involved at most once: by value if any involved object cites it by value or it fills a hole, and
as a lemma otherwise.

Each constant is given a **name**:

- a built-in, its Lean name from the first entry of the built-in table that has its reference;
- `C`, and a construction cited by value or as a lemma, `sha256_<digest>` of its content hash;
- a construction that fills a hole, and a goal that is an open hole, `hole_sha256_<digest>` of
  the goal's content hash;
- the constant that a `def`, `opaque` or `axiom` declares, `sha256_<digest>` of its content hash;
- a member of a `lean4/inductive` or `lean4/quot` whose content hash has digest `<d>`, a name
  whose first component is `sha256_<d>`, followed by numeric components and strings:

  | Member                                        | Name                 |
  | --------------------------------------------- | -------------------- |
  | the type at index `t` of `types`              | `sha256_<d>.t`       |
  | the constructor at index `j` of that type     | `sha256_<d>.t.j`     |
  | the recursor of the type at index `t`         | `sha256_<d>.t.rec`   |
  | the `k`-th recursor of a nested occurrence    | `sha256_<d>.0.rec_k` |
  | the constant at index `i` of a `lean4/quot`   | `sha256_<d>.i`       |

  where `t`, `j` and `i` are numeric components and `k` counts from 1.

The universe parameters of a declaration are named `u_0`, `u_1`, and so on, by position, except
that a recursor's extra universe parameter (Section 4.4) is named `u`, and those of the `Quot`
constants are named `u` and `v`.

Note: These are the names that Lean's kernel gives the constructors and recursors it generates:
a constructor's name extends its type's, a recursor is `rec` after its type's, and the auxiliary
recursors of nested occurrences are `rec_1`, `rec_2` and so on after the first type's.

The declarations are **ordered**: of those not yet placed whose needs have all been placed, the
next is the one whose first name is least, comparing the texts of names (each component, a
numeric one in decimal, joined by `.`) in bytewise order. The definition of `C` is placed last;
in an export of `D`, no declaration is placed last. A
declaration **needs** the names of the constants that its expressions and its recursors' rules
name, other than its own, and of the built-ins that its literals involve. An inductive block is
one declaration, whose names are those of its members in order, and each `Quot` constant is a
declaration of its own.

Composition fails if an object involved is not well-formed, or is missing, or has another
`spec_lang`; if a reference names an object of the wrong kind; if the filling assigns to a goal a
construction for another goal or lacks one for a hole; or if the declarations refer to one another
in a cycle.

Kernel composition **with open holes** is the same, except that a filling may leave a hole open by
assigning it no construction, and composition does not fail for it: the hole's goal is involved,
as the table above says, in place of a construction that fills it. Where the filling leaves no hole
open, it forms exactly the export that kernel composition forms.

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

where `R` is the release that checks the export (Section 7.2) and `G` the commit that Section 2
lists for it.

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
| `["nat", n]`, `["str", s]`             | `{"ie":k,"natVal":n}`, `{"ie":k,"strVal":s}` with `n` and `s` as strings |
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
`ty` and its rules' `rhs`, with its own. The declaration of a construction has a part for its
goal's `spec` and, unless it is a lemma, one for its `term`, both with the goal's universe
parameters. Each `Quot` constant, and every other declaration, has one part, whose roots are
those of Section 4.1. The items of an export are those that writing its
declarations in order uses, each numbered when first used.

Each declaration's line is one of the following, with `[n, …]` its universe parameters' names, `t`
and `v` the numbers of its type and value, and every name by its number:

| Declaration                               | Line                                                     |
| ----------------------------------------- | -------------------------------------------------------- |
| `lean4/def`, `C`, a construction by value or filling a hole | `{"def":{"all":[c],"hints":H,"levelParams":[n,…],"name":c,"safety":"safe","type":t,"value":v}}` |
| `lean4/opaque`                            | `{"opaque":{"all":[c],"isUnsafe":false,"levelParams":[n,…],"name":c,"type":t,"value":v}}` |
| `lean4/axiom`, a lemma                    | `{"axiom":{"isUnsafe":false,"levelParams":[n,…],"name":c,"type":t}}` |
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

Note: The vectors of `vectors/lean4.json` give exports in full. An implementation that writes
the same export from the same objects agrees with every other, byte for byte, which lets a node
cache a check by the export's hash.

## 7. Acceptance

### 7.1. Source Constructions

A well-formed complete source-form construction `C` satisfies its source-form goal `G` if and only
if, for the module `M` that source composition forms for `C`:

1. the release of `C`'s source, elaborating `M` as a file with no `import` command, so that it
   imports only Lean's prelude, and with every option at its default value, reports no error;
2. Lean's parser reads `M` as exactly its declarations, one command each, with each `<spec>` the
   type of its definition and each term its value. No spec or term may end its declaration and begin
   another command;
3. the kernel of that release accepts every declaration of `M`; and
4. the constant `sha256_<digest>` of `C`'s declaration depends on no axiom other than `propext`,
   `Quot.sound` and `Classical.choice`, as Lean's `#print axioms` reports.

A partial construction, together with a filling, satisfies its goal if and only if the same
conditions hold for the module that composition forms with that filling.

A partial construction, together with a filling that leaves some or all of its holes open,
satisfies its goal **relative to its holes** ([CORE], Section 7) if and only if conditions 1 to 3
hold for the module that source composition with open holes forms with that filling, and
condition 4 holds with the axioms `hole_sha256_<digest>` of the open holes also allowed.

Note: An open hole is an assumption, as `sorry` is, but a named one: its name is its goal's
content hash, so the holes that a construction leaves open are exactly the goals in its `holes`,
each of which can be solved on its own. `sorry` itself stays excluded by condition 4.

Note: Condition 4 excludes `sorryAx`, any axiom that a term or a cited construction declares, and
`Lean.ofReduceBool`, on which `native_decide` rests. Condition 2 means that a construction is one
definition, and cannot add a command such as `axiom` or `set_option` to the module.

### 7.2. Kernel Constructions

A well-formed complete kernel-form construction `C` satisfies its kernel-form goal `G` if and only
if, for the export `X` that kernel composition forms for `C`:

1. Lean's kernel, at a release that the version lists, accepts every declaration of `X`, added in
   the order of `X`, and generates for each inductive block exactly the constructors and
   recursors that `X` declares for it; and
2. no `lean4/axiom` definition is involved in the composition other than the three axioms of the
   built-in table.

`C` is **complete in its lemmas** once every lemma involved satisfies its own goal, in turn.

A partial construction, together with a filling, satisfies its goal if and only if the same
conditions hold for the export that composition forms with that filling.

A partial construction, together with a filling that leaves some or all of its holes open,
satisfies its goal **relative to its holes** ([CORE], Section 7) if and only if the same conditions
hold for the export that kernel composition with open holes forms with that filling. Condition 2
does not count the axioms of the open holes, which are not `lean4/axiom` definitions.

Note: The definition of `C` has its goal's type, so condition 1 checks that `C`'s term has that
type. A lemma's statement enters the export as an axiom, and condition 2 does not count it,
since the lemma is a construction checked on its own. A node relies on `C` once `C` and each of
its lemmas is accepted.

Note: `leanchecker --from-export` of release `4.35.0` adds declarations in an order of its own that
follows the constants an expression names, but not the built-ins that its literals involve, so it
can add a declaration with a string literal before `String.ofList` and reject a satisfying export.
`tools/lean4/Check.lean` is the same check with the literal built-ins added first.

Note: The axioms are structural: a node finds them in the objects involved, without Lean. A node
or a requester MAY allow fewer, for example refusing `Classical.choice` for constructive
mathematics, as a policy of its own.

Lean's kernel is the reference: a construction satisfies its goal if and only if the kernel of a
release that the version lists accepts its export. A node MAY check with another kernel, such as
nanoda or lean4lean ([CORE], Section 4.1), which is correct only as far as it agrees with Lean's
kernel. A node SHOULD record which kernel accepted each construction ([CORE], Section 11).

### 7.3. Across Forms

A kernel-form construction `C` satisfies a source-form goal `G` if and only if it satisfies the
kernel-form goal `K` whose `spec` is the elaborated type of `G` (Section 8.1), with the `context`
that Section 4.5 requires. A source-form construction satisfies only a source-form goal
(Section 3.4).

### 7.4. Kernel Definitions

A well-formed kernel-form definition `D` is accepted ([CORE], Section 4) if and only if, for the
export `X` that kernel composition forms for `D`:

1. Lean's kernel, at a release that the version lists, accepts every declaration of `X`, added in
   the order of `X`, and generates for each inductive block exactly the constructors and
   recursors that `X` declares for it; and
2. no `lean4/axiom` definition is involved in the composition, `D` included, other than the three
   axioms of the built-in table.

As with a construction, a lemma that `D` reaches enters `X` as an axiom of its goal's type, and
`D` is complete in its lemmas once each of them satisfies its own goal.

Note: Condition 2 means that a definition of a new axiom is never accepted, just as a
construction that involves one is never accepted (Section 7.2). The definitions of the built-in
table are accepted with the version, as their exports show.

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
goal's cited constructions (Section 6.1), followed by

```
def sha256_identity : <spec> := sorry
```

Elaboration is as Section 7.1 elaborates a module. The constant `sha256_<digest>` of a cited
construction is translated to the reference `["value", h]`, where `h` is that construction's
content hash.

A goal has no elaborated type if elaboration reports an error, for example because the `spec` is
not a type, or if a cited construction is partial. Such a goal has no identity key, and its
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
| `["nat", n]`           | `["nat", n]`                                           |
| `["str", s]`           | `["str", s]`                                           |
| `["proj", r, i, e]`    | `["proj", ref key of r, i, key of e]`                  |

The **ref key** of `["def", h]`, `["lemma", h]` or `["value", h]` is `h`, as a byte string of its
multihash, and of `["member", h, i]` is the array `[h, i]`. So a goal that cites a construction
has the same key whichever way it cites it.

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
Section 2, of the array

```
["lean4/identity", spec_lang, uparams of T, key of T]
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
   `Quot` declarations of the kernel become one `lean4/quot` definition. An inductive block's
   recursors are ordered as Section 4.4 requires, whatever order the environment lists them in.
3. Every expression is written as a canonical table (Section 4.1), its universe parameters by
   position, and every constant `n` as a reference: the reference of `n` in the built-in table, if
   it has one; `["self", i]` within its own block; `["def", h]` or `["member", h, i]` for the
   definition that declares it; and for a theorem's construction `h`, `["lemma", h]` within the
   type or value of a theorem, and `["value", h]` within a definition.
4. A partial or unsafe declaration, or one that refers to one, has no translation.

The `context` and `deps` of each object are then those that Section 4.5 requires.

Note: The built-in table's own references come from translating the prelude with these rules.
A declaration that did not change between two releases translates to the same objects, which is
what lets a node share them across releases (Section 2).

## 10. Security Considerations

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

**Lemmas.** A construction accepted with its lemmas as statements is no stronger than its lemmas.
A node should rely on it only once each lemma is accepted, and should revoke what rests on a lemma
that is refused.

**Axioms.** An accepted construction may rest only on the axioms of Section 7.2. A node that
permits fewer may impose its own policy, but then rejects constructions that satisfy their goals.

**Size.** A node may bound the size of an export and the time of a check, and refuse a
construction beyond its bounds.

## 11. References

### 11.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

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

## Appendix A. The Built-in Table of Version 1

The references of the following constants, translated from release `4.35.0` by Section 9, in
order. Each hash is written in hexadecimal. The
vectors of `vectors/lean4.json` hold the same table, with the objects that the references name.

| Lean name | Role | Reference |
| --------- | ---- | --------- |
| `Nat` | kernel | `["member", 1220bf0e1c490b2451d04e9c09d5c9c361479b54250e10cebd70597cd4968a64bf94, 0]` |
| `Nat.zero` | kernel | `["member", 1220bf0e1c490b2451d04e9c09d5c9c361479b54250e10cebd70597cd4968a64bf94, 1]` |
| `Nat.succ` | kernel | `["member", 1220bf0e1c490b2451d04e9c09d5c9c361479b54250e10cebd70597cd4968a64bf94, 2]` |
| `Nat.add` | kernel | `["def", 122068dd7daa5110251de29344a9c033cdfc14e460b95f0f7de71911cf838daa4131]` |
| `Nat.sub` | kernel | `["def", 122093030795c32adf4ed9082853a7070bf67cb3956d7deafa4c1a1399de472075c7]` |
| `Nat.mul` | kernel | `["def", 1220898f489c31ce1dde5e280d1204da8a300108f7db7b6b85b8412a91ad2c54230b]` |
| `Nat.pow` | kernel | `["def", 1220a87b8426de7d224f0700ddbec06dd79daa67ccd798847106cfda78295d6e38a0]` |
| `Nat.gcd` | kernel | `["def", 1220104f677bc45cb2335f20d206baecb3f20cdfc902656662f517a722885ecd7e40]` |
| `Nat.div` | kernel | `["def", 12202341fb01e280cc304332da65688d4a25eaaa0f98949818fd9e922888f98f802d]` |
| `Nat.mod` | kernel | `["def", 122036b8a811bdd66b1193b62e19d1e6632062273f6a60bdc1a04d138d188d788cf7]` |
| `Nat.beq` | kernel | `["def", 12203decc66ee42e9c57ca37bce23b0ff5a7a17ebfeaf58d74e01c654722d947eb64]` |
| `Nat.ble` | kernel | `["def", 1220ca0e4394f90135639954c8fc5e63c77f2c359d094a15dbf843eafcb740f6e752]` |
| `Nat.land` | kernel | `["def", 1220d1a726ff3061140bc210644b6afb9f79e681d29542e88fcfb7e6ca04f88f5fc5]` |
| `Nat.lor` | kernel | `["def", 1220182e2287c41565b73adbb6de037aae05388264024a17e171571796f4a798d14d]` |
| `Nat.xor` | kernel | `["def", 1220459c2b2cb37d12d2a2d79bb057a0c5c08f7ec3bc80408d53eeeedf3643d7cc87]` |
| `Nat.shiftLeft` | kernel | `["def", 1220874cf459246eb87631a08d967c03f9441f15cb16e8b6f1443e07b9bd20e68845]` |
| `Nat.shiftRight` | kernel | `["def", 122045815510dd40c3717ef86312890933228ee38315320e727410857cfb418d2743]` |
| `String` | kernel | `["member", 1220c62076d60c91bba50e0d90837ac368ad9802ad4f76c950bd242495ab6a1c6be2, 0]` |
| `String.ofList` | kernel | `["def", 1220b2554b5538907b4be6a1520ac327aa711919601477b799aa488e3071bcd4e676]` |
| `Char` | kernel | `["member", 1220fe2bd963f7af46c24e26021e1abf6641d0f2f7c4aff9eb2d5b4a15bb835d9f2b, 0]` |
| `Char.ofNat` | kernel | `["def", 1220ea3b90bd3e49a2a6d314e9bcbdb2895d5f08de8bfb998f35d0b26d68e04763e0]` |
| `List` | kernel | `["member", 1220fce3a0cc9da76f01235dad7823c3c5e476b105ae15267af47683c2e1f5442d3d, 0]` |
| `List.nil` | kernel | `["member", 1220fce3a0cc9da76f01235dad7823c3c5e476b105ae15267af47683c2e1f5442d3d, 1]` |
| `List.cons` | kernel | `["member", 1220fce3a0cc9da76f01235dad7823c3c5e476b105ae15267af47683c2e1f5442d3d, 2]` |
| `Bool` | kernel | `["member", 12203298efd8f56f1f59748f6dbb8453ce26450ad4872b0d64415aa6150040d51e8a, 0]` |
| `Bool.true` | kernel | `["member", 12203298efd8f56f1f59748f6dbb8453ce26450ad4872b0d64415aa6150040d51e8a, 2]` |
| `eagerReduce` | kernel | `["def", 12206f6882b46031ea8adecec37779fdcd3fe5dea486b6aa4983b38d9108950cb5c9]` |
| `Eq` | kernel | `["member", 12202b01884618c2b3b7cfed38a04e984c45ff01d18a6697738dc146714bb1d240cf, 0]` |
| `Quot` | kernel | `["member", 1220dc72d70d2ebd239bb8c021d959cf1f6e0ab8b1a7aa7fc59d676bb89707c3afc0, 0]` |
| `Quot.mk` | kernel | `["member", 1220dc72d70d2ebd239bb8c021d959cf1f6e0ab8b1a7aa7fc59d676bb89707c3afc0, 1]` |
| `Quot.lift` | kernel | `["member", 1220dc72d70d2ebd239bb8c021d959cf1f6e0ab8b1a7aa7fc59d676bb89707c3afc0, 2]` |
| `Quot.ind` | kernel | `["member", 1220dc72d70d2ebd239bb8c021d959cf1f6e0ab8b1a7aa7fc59d676bb89707c3afc0, 3]` |
| `outParam` | kernel | `["def", 1220856c4b418edd6c52b8862dade35b6db7d45ef965f59a9e2f51ced50513f3be21]` |
| `semiOutParam` | kernel | `["def", 1220856c4b418edd6c52b8862dade35b6db7d45ef965f59a9e2f51ced50513f3be21]` |
| `optParam` | kernel | `["def", 12204f58b5d931721d18b04069ded335f4ac5992fcd6a8ec8f56df47bbcb877aff61]` |
| `autoParam` | kernel | `["def", 1220154a5439be11c332ce73e71a2a0a9c2bec437dbafb3c83215caa461e3f141fb3]` |
| `propext` | axiom | `["def", 1220ef1568406b470d63a7767acd9e10db0bfc42dc17cf39067941d563acaf811775]` |
| `Quot.sound` | axiom | `["def", 122096c2087660ea11c073b5d2424b939fc150cc6aee096555a95ff409d1148c70c8]` |
| `Classical.choice` | axiom | `["def", 122028bb396edfc3892e1586e0551df64a8824b5c9998b49720cc7f553c215be98d5]` |
| `Not` | identity | `["def", 1220cd0c190ca2c61ec00203d022c97fb6432e27aa86d4b201ebe3fe446ec0f7454e]` |
| `Ne` | identity | `["def", 12205e4e81746642c0bbd02c35cc7cbd5704608af5fe791011e15941eca806d404a8]` |
| `GT.gt` | identity | `["def", 122083ac53e68d3a8f6905efbd9aef1fe9185078710f81ef15073a67902b4d4c245b]` |
| `LT.lt` | identity | `["def", 12207112aa2e7bb10ae1b1236f888111abf3038aab513844d29ad4b0ba01e0a004ca]` |
| `GE.ge` | identity | `["def", 122083ac53e68d3a8f6905efbd9aef1fe9185078710f81ef15073a67902b4d4c245b]` |
| `LE.le` | identity | `["def", 12207112aa2e7bb10ae1b1236f888111abf3038aab513844d29ad4b0ba01e0a004ca]` |
| `False` | identity | `["member", 122076e09b3e81c08ed8380c39fcd2fb653306a358845f5c9289655aa4d54b7928c7, 0]` |
| `Bool.false` | block | `["member", 12203298efd8f56f1f59748f6dbb8453ce26450ad4872b0d64415aa6150040d51e8a, 1]` |
| `Bool.rec` | block | `["member", 12203298efd8f56f1f59748f6dbb8453ce26450ad4872b0d64415aa6150040d51e8a, 3]` |
| `Char.mk` | block | `["member", 1220fe2bd963f7af46c24e26021e1abf6641d0f2f7c4aff9eb2d5b4a15bb835d9f2b, 1]` |
| `Char.rec` | block | `["member", 1220fe2bd963f7af46c24e26021e1abf6641d0f2f7c4aff9eb2d5b4a15bb835d9f2b, 2]` |
| `Eq.rec` | block | `["member", 12202b01884618c2b3b7cfed38a04e984c45ff01d18a6697738dc146714bb1d240cf, 2]` |
| `Eq.refl` | block | `["member", 12202b01884618c2b3b7cfed38a04e984c45ff01d18a6697738dc146714bb1d240cf, 1]` |
| `False.rec` | block | `["member", 122076e09b3e81c08ed8380c39fcd2fb653306a358845f5c9289655aa4d54b7928c7, 1]` |
| `List.rec` | block | `["member", 1220fce3a0cc9da76f01235dad7823c3c5e476b105ae15267af47683c2e1f5442d3d, 3]` |
| `Nat.rec` | block | `["member", 1220bf0e1c490b2451d04e9c09d5c9c361479b54250e10cebd70597cd4968a64bf94, 3]` |
| `String.ofByteArray` | block | `["member", 1220c62076d60c91bba50e0d90837ac368ad9802ad4f76c950bd242495ab6a1c6be2, 1]` |
| `String.rec` | block | `["member", 1220c62076d60c91bba50e0d90837ac368ad9802ad4f76c950bd242495ab6a1c6be2, 2]` |

## Appendix B. The Built-in Table of Version 2

The references of the following constants, translated from release `4.37.0-rc1` by Section 9, in
order, as Appendix A writes them. The vectors of `vectors/lean4.json` hold the same table, with the
objects that the references name.

| Lean name | Role | Reference |
| --------- | ---- | --------- |
| `Nat` | kernel | `["member", 12203cf79244d4503a0f65dc2b8089d2c188b9948cb3515c93ca3e3f384120a7a527, 0]` |
| `Nat.zero` | kernel | `["member", 12203cf79244d4503a0f65dc2b8089d2c188b9948cb3515c93ca3e3f384120a7a527, 1]` |
| `Nat.succ` | kernel | `["member", 12203cf79244d4503a0f65dc2b8089d2c188b9948cb3515c93ca3e3f384120a7a527, 2]` |
| `Nat.add` | kernel | `["def", 1220a875b235d130226b5e03fb8b7e7b38b5abeabde1845679da753a6e4d35365fbf]` |
| `Nat.sub` | kernel | `["def", 1220c384202cd19cf073a6effbaa481c5266d864f5505f3a94f13a970de22d45fe39]` |
| `Nat.mul` | kernel | `["def", 122052df5fcdbc75e115f6afdea5d5b68f3e0d911b568e55260e9d6421129b3cc5ed]` |
| `Nat.pow` | kernel | `["def", 122010c7cfee48a9056ea124ea6eb2296bedca826b638497a27cbc6343c39a500725]` |
| `Nat.gcd` | kernel | `["def", 12204c8e3307c93d6fbadd26e598d96b88705b0564748b465ff0fea5686f4d8f8c20]` |
| `Nat.div` | kernel | `["def", 12207f95ad5501e5d825253d3e4475d8238af6e3547c2b8556a38ab7fa07cab640d4]` |
| `Nat.mod` | kernel | `["def", 12206533acfac306cd363739462d8502740cfdcaff528b7f6538570527e2168b00ee]` |
| `Nat.beq` | kernel | `["def", 12202b01c32b82b5da05bcadb90f5b46130b147ca604e0fa34b1b448ac941915b398]` |
| `Nat.ble` | kernel | `["def", 12201d013346a5d7cc2d16c0dd61620d0ce5fb5f8a228f0df368239af1e81f008336]` |
| `Nat.land` | kernel | `["def", 1220fef906c65ea95490470f7715acb877729a69a4161a11cb3a8d588e1c5cc048bf]` |
| `Nat.lor` | kernel | `["def", 1220ba71f12113cb8c44eb5e1b2338058084e3b3e48b1513e056b2778dc123fdec15]` |
| `Nat.xor` | kernel | `["def", 1220c6c5eda0e336c3c478ac009e518ec9a4305e581c76e2f2ba5d739a7e3d39b47f]` |
| `Nat.shiftLeft` | kernel | `["def", 122037db5f0a60a50d283b9929200084f13d1054f511a13b11bcd4ce7de647459b19]` |
| `Nat.shiftRight` | kernel | `["def", 12207f6904b098c309827256793e1847140e6e382d94e6248680a0f4c4f8dc205eec]` |
| `String` | kernel | `["member", 1220af653d2ff789984b026e916c93745adf3d3e28b7ddb2bd59649b6119ea07f260, 0]` |
| `String.ofList` | kernel | `["def", 1220e6ac8414368a87b7a67548d33ad31608622b573bca41e90c382cd30a1389c56b]` |
| `Char` | kernel | `["member", 12204d5947fd314152fa5ebdb41c08f4c26f2d12d6de59fa0438b0a8f302092f86a8, 0]` |
| `Char.ofNat` | kernel | `["def", 12200b9786b7c3a521ea8c656867a0bb1c043403e80cd5542fd81b4b40c8c7547ff4]` |
| `List` | kernel | `["member", 1220ce48d082785bb645566345023305fb503f7a9656b3ff42a5c5f899af3a1fcf11, 0]` |
| `List.nil` | kernel | `["member", 1220ce48d082785bb645566345023305fb503f7a9656b3ff42a5c5f899af3a1fcf11, 1]` |
| `List.cons` | kernel | `["member", 1220ce48d082785bb645566345023305fb503f7a9656b3ff42a5c5f899af3a1fcf11, 2]` |
| `Bool` | kernel | `["member", 1220e479183be7135fe7bf7c271eae9ff1033f4efcc8e399334a65341070b65075c8, 0]` |
| `Bool.true` | kernel | `["member", 1220e479183be7135fe7bf7c271eae9ff1033f4efcc8e399334a65341070b65075c8, 2]` |
| `eagerReduce` | kernel | `["def", 122090c07f78d6edb73bbb76593d60930b456d6344f18537ef361c3b8d7035bc13e5]` |
| `Eq` | kernel | `["member", 1220731d9c285bfb23c20fef1edc34b658f07e19ab36141895e5caa84e3dd8d830e4, 0]` |
| `Quot` | kernel | `["member", 12209ae1824c39c493672f5d6cecb9ce26019eb49214fce7b7ef1c410a6522035ca1, 0]` |
| `Quot.mk` | kernel | `["member", 12209ae1824c39c493672f5d6cecb9ce26019eb49214fce7b7ef1c410a6522035ca1, 1]` |
| `Quot.lift` | kernel | `["member", 12209ae1824c39c493672f5d6cecb9ce26019eb49214fce7b7ef1c410a6522035ca1, 2]` |
| `Quot.ind` | kernel | `["member", 12209ae1824c39c493672f5d6cecb9ce26019eb49214fce7b7ef1c410a6522035ca1, 3]` |
| `outParam` | kernel | `["def", 1220a17ccbaedb527a7acada0207b885a8901118372bec428f1a65ab65e9f0f4b475]` |
| `semiOutParam` | kernel | `["def", 1220a17ccbaedb527a7acada0207b885a8901118372bec428f1a65ab65e9f0f4b475]` |
| `optParam` | kernel | `["def", 1220808ed9ba43a005996349b326c28995b6672098fef1402e7c80ffaa897b16855d]` |
| `autoParam` | kernel | `["def", 1220d2754f0d22572a1f1dac1de27defb43124b92d0d69f44d0aa36538ce73f55c7e]` |
| `propext` | axiom | `["def", 122051b60c1027443f8898f29ab32f30186e65151fbc2335379de32dc5f74080931b]` |
| `Quot.sound` | axiom | `["def", 1220540160a57da6652e88d3a938389daa736b44a86503eb2cc97b5c63b8acd339ec]` |
| `Classical.choice` | axiom | `["def", 122016946b0785f36b0ad50fa74d34b0e90292d432395d56f2e39a06e7af18f71fdb]` |
| `Not` | identity | `["def", 1220a63faf8c29300a20bfc0adb7c4b6bfba5913fe06c2a419951ccad4406cd47675]` |
| `Ne` | identity | `["def", 12203bd103ffcdee220d2cca57b77093405b71754cbac36883fd2c5457a577d0a052]` |
| `GT.gt` | identity | `["def", 1220dca8984986aa3daf8f17300709aa1abe80a72db2d27e486941e027afb0bb4f66]` |
| `LT.lt` | identity | `["def", 122061dfb93890b319ee0509b198f005248768e2d7d3cd1ac192ffa18b5dab05c0dc]` |
| `GE.ge` | identity | `["def", 1220dca8984986aa3daf8f17300709aa1abe80a72db2d27e486941e027afb0bb4f66]` |
| `LE.le` | identity | `["def", 122061dfb93890b319ee0509b198f005248768e2d7d3cd1ac192ffa18b5dab05c0dc]` |
| `False` | identity | `["member", 1220a7d5ad266e6b546d6ac1a88a63eb16f9bbf1bbe82665953a49a79020a0c81f7c, 0]` |
| `Bool.false` | block | `["member", 1220e479183be7135fe7bf7c271eae9ff1033f4efcc8e399334a65341070b65075c8, 1]` |
| `Bool.rec` | block | `["member", 1220e479183be7135fe7bf7c271eae9ff1033f4efcc8e399334a65341070b65075c8, 3]` |
| `Char.mk` | block | `["member", 12204d5947fd314152fa5ebdb41c08f4c26f2d12d6de59fa0438b0a8f302092f86a8, 1]` |
| `Char.rec` | block | `["member", 12204d5947fd314152fa5ebdb41c08f4c26f2d12d6de59fa0438b0a8f302092f86a8, 2]` |
| `Eq.rec` | block | `["member", 1220731d9c285bfb23c20fef1edc34b658f07e19ab36141895e5caa84e3dd8d830e4, 2]` |
| `Eq.refl` | block | `["member", 1220731d9c285bfb23c20fef1edc34b658f07e19ab36141895e5caa84e3dd8d830e4, 1]` |
| `False.rec` | block | `["member", 1220a7d5ad266e6b546d6ac1a88a63eb16f9bbf1bbe82665953a49a79020a0c81f7c, 1]` |
| `List.rec` | block | `["member", 1220ce48d082785bb645566345023305fb503f7a9656b3ff42a5c5f899af3a1fcf11, 3]` |
| `Nat.rec` | block | `["member", 12203cf79244d4503a0f65dc2b8089d2c188b9948cb3515c93ca3e3f384120a7a527, 3]` |
| `String.ofByteArray` | block | `["member", 1220af653d2ff789984b026e916c93745adf3d3e28b7ddb2bd59649b6119ea07f260, 1]` |
| `String.rec` | block | `["member", 1220af653d2ff789984b026e916c93745adf3d3e28b7ddb2bd59649b6119ea07f260, 2]` |
