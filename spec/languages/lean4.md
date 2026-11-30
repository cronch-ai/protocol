# Cronch Federation Protocol: Lean 4 (`lean4`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `lean4`, the language definition ([CORE], Section 7) under which goals are
types of Lean 4 and constructions are their terms: a goal that is a proposition is constructed by a
proof, and a goal that is a type of data, such as a function type with properties, by a program. A
specification and a term are Lean source. A goal names each construction it cites, and a
construction each construction it cites and each of its holes, by a name derived from the content
hash, so that a node without Lean can read them from the bytes. Composition declares each of them as
a definition before the construction's own, and acceptance is Lean's: the module so formed
elaborates, the kernel accepts it, and it assumes no axiom beyond Lean's three. Goals whose
statements Lean elaborates to the same type share an identity hash, by which `reuse/v1` finds
constructions for equivalent goals.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the three things that [CORE], Section 7, requires of a language
definition: the encoding of specifications and terms (Section 3), composition (Section 4) and
acceptance (Section 5). It also defines an identity function for `reuse/v1` (Section 6). It
defines no definitions: a goal's `context` names constructions only (Section 3.2).

How a node produces terms, by tactics, search or a model, is outside the scope of this document,
as is the choice of checker ([CORE], Section 4.1).

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Lean text
: A string of bytes that meets the requirements of Section 3.1.

Program
: A construction for a goal whose `spec` is a type of data rather than a proposition.

Name
: The Lean identifier by which a term refers to a hole or to a cited construction (Section 3.4).

Module
: The Lean source that composition produces, and that acceptance checks (Section 4).

Well-formed
: Of a goal or construction: meeting every requirement of Section 3. Only well-formed objects
  are composed or checked.

Elaborated type
: The type, and the universe parameters, to which Lean elaborates a goal's `spec` (Section 6.1).

Key
: The SHA-256 digest by which a part of an elaborated type is identified (Section 6.2).

## 2. Identifier

The `spec_lang` of a goal in this language is `lean4@` followed by the version of a release of
Lean 4 [LEAN], without the release tag's leading `v`, for example `"lean4@4.35.0"`. The goal is
stated in the language that release implements, and its constructions are checked with it
(Section 5). Goals that differ only in the Lean version have different content hashes, and a
construction for one does not satisfy the other.

The axioms that an accepted construction may assume are fixed by this document, not by the
version (Section 5).

## 3. Encoding

### 3.1. Lean Text

A specification and a term are Lean text: a string of bytes that

1. is valid UTF-8 [RFC3629];
2. is not empty;
3. contains no control character other than U+0009 (tab) and U+000A (line feed): no carriage
   return, and no character from U+0000 to U+001F or U+007F otherwise; and
4. neither begins nor ends with U+0009, U+000A or U+0020 (space).

Note: A producer obtains Lean text from source by replacing each CR LF with LF and removing
leading and trailing whitespace. Without these rules, one proof saved by two editors would have
two content hashes.

### 3.2. Goals

A goal's `spec` is the Lean text of a single type, as it is written after the colon in
`def t : <spec> := …`: a proposition, such as the statement of a theorem, or a type of data, such
as `{ f : List Nat → List Nat // ∀ l, (f l).length = l.length }`.

A `spec` may cite constructions, by the names of Section 3.4, and MUST NOT refer to a hole. The
digests of its citations (Section 3.5) MUST be exactly those of the hashes in the goal's
`context`. A goal thereby states a property of a construction, or asks for the value of a program
at an input:

```
{ y : Nat // y = sha256_<digest> 41 }
```

Note: A later version of this document may define definitions, such as a library of Lean modules
that a goal imports, and allow a goal's `context` to name them. A goal whose `context` names only
constructions keeps its meaning under that version.

### 3.3. Constructions

A construction's `term` is the Lean text of a single term of its goal's type, as it is written
after `:=` in `def t : <spec> := <term>`: a proof, or a program. It may be a tactic block, such as
`by simp`.

Every hole of a construction MUST have the `spec_lang` of the construction's goal, and MUST be
a well-formed goal. The term's references (Section 3.5) MUST name exactly the holes in `holes`
and the constructions in `deps`.

### 3.4. Names

The digest of a content hash is its 32 bytes after the multihash code and length ([CORE],
Section 3.2), written as 64 lowercase hexadecimal digits.

- A construction is cited by the name `sha256_` followed by the digest of its content hash.
- A hole is referred to by the name `hole_sha256_` followed by the digest of its goal's content
  hash.

For example, the goal `∀ (a b : Nat), a + b = b + a` in `lean4@4.35.0`, the vector "goal" of
`vectors/objects.json`, has the content hash
`sha256:b832f5e83e8e4dc9ee0389b66016be32ba42ad7b5af70512865dc8631aa7ac3b`, and a construction
refers to it as a hole by the name
`hole_sha256_b832f5e83e8e4dc9ee0389b66016be32ba42ad7b5af70512865dc8631aa7ac3b`.

Note: A name is the text representation of a content hash ([CORE], Section 3.2) with `_` in
place of `:`, which a Lean identifier cannot contain. The prefix `hole_` keeps a hole apart from
a citation.

### 3.5. References

The references of a term or a `spec` are found in its bytes, with no Lean toolchain. Each occurrence
of the bytes `sha256_` in it is a reference:

- a reference to a hole if the five bytes before it are `hole_`, and
- a citation otherwise.

The 64 bytes after each occurrence MUST be lowercase hexadecimal digits, and are the digest that
it refers to. A term refers to a hole whose goal has that digest, or cites the construction whose
content hash has it.

The digests of a term's references to holes MUST be exactly those of the goals in `holes`, and
the digests of its citations exactly those of the hashes in `deps`. A term may refer to a hole, or
cite a construction, more than once.

Note: An occurrence inside a Lean comment or string literal is a reference too. This keeps the
rule independent of Lean's syntax, at the cost of refusing a term that mentions a name it does
not use.

## 4. Composition

Composition forms the module that acceptance checks. Its inputs are a construction `C`, the
cited constructions (below), the goal of each construction, and a **filling**: an assignment of a
construction to each goal that is a hole of a construction in the composition. A filling assigns
one construction to each goal, which fills every hole with that goal ([CORE], Section 4.2).

The **cited** constructions are those in the `deps` of `C`, of a construction in the filling, or of
a cited construction, and those in the `context` of the goal of any of these constructions or of a
hole, recursively. The module has one **declaration** for each of the following, where `<digest>` is
a digest (Section 3.4) and a line feed follows `:=`:

1. for `C` and for each cited construction, `def sha256_<digest> : <spec> :=` and the
   construction's term, where `<digest>` is that of the construction's content hash and `<spec>`
   is the `spec` of its goal;
2. for each goal that is a hole of `C`, of a construction in the filling or of a cited
   construction, `def hole_sha256_<digest> : <spec> :=` and the term of the construction that
   the filling assigns to it, where `<digest>` is that of the goal's content hash and `<spec>` is
   the goal's `spec`.

A declaration **declares** its name, and **needs** the names of its term's references and of its
`<spec>`'s citations (Section 3.5). The module is the declarations, each followed by two line feeds,
in the following order: of the declarations not yet placed whose needs have all been placed, the
next is the one whose name is least in bytewise order. Since every other declaration is needed by
`C`'s, directly or not, `C`'s is last.

Composition fails if:

- an object involved is not well-formed;
- the goal of a construction involved has a `spec_lang` other than that of `C`'s goal;
- the filling assigns to a goal a construction for another goal, or lacks a construction for a
  hole; or
- no order exists, because the needs form a cycle.

Note: [CORE], Section 7 requires composition to fail if a term refers to a hole that `holes` does
not contain, or `holes` contains a goal the term does not refer to. Such a construction is not
well-formed (Section 3.5), so its composition fails on the first condition.

Note: A complete construction that cites only complete constructions needs no filling. Its module
is the definitions it cites, recursively, followed by its own.

Note: Every declaration is a `def`, whether its type is a proposition or not, since a `theorem`
must be a proposition and composition does not elaborate the `spec` to find out. Lean's
`linter.defProp` reports a warning for a `def` whose type is a proposition. It is not an error,
and does not affect acceptance.

Note: A program and the proofs of its properties are best composed as separate constructions: the
program, and a goal that cites it for each property. A function that a term defines with
`let rec` cannot be unfolded by a proof within the same term.

## 5. Acceptance

A well-formed complete construction `C` satisfies its goal `G`, whose `spec_lang` is
`lean4@<version>`, if and only if, for the module `M` that composition forms for `C`:

1. the release `<version>` of Lean 4, elaborating `M` as a file with no `import` command, so that
   it imports only Lean's prelude, and with every option at its default value, reports no error;
2. Lean's parser reads `M` as exactly its declarations, one command each, with each `<spec>` the
   type of its definition and each term its value. No spec or term may end its declaration and begin
   another command;
3. the kernel of that release accepts every declaration of `M`; and
4. the constant `sha256_<digest>` of `C`'s declaration depends on no axiom other than `propext`,
   `Quot.sound` and `Classical.choice`, as Lean's `#print axioms` reports.

A partial construction, together with a filling, satisfies its goal if and only if the same
conditions hold for the module that composition forms with that filling.

Note: Condition 4 excludes `sorryAx`, any axiom that a term or a cited construction declares, and
`Lean.ofReduceBool`, on which `native_decide` rests. Condition 2 means that a construction is one
definition, and cannot add a command such as `axiom` or `set_option` to the module, nor mark it
`partial`, `unsafe`, `noncomputable` or `@[implemented_by]`.

Note: Lean compiles a `def` whose type is not a proposition, and reports an error if it cannot,
for example because the term uses `Classical.choice` to produce data. A program that is accepted
can therefore be run. Its acceptance does not depend on the compiler's correctness, since the
kernel checks it, but a node that runs it compiled trusts the compiler too.

Note: A goal that asks for the value of a program at an input (Section 3.2) is checked by the
kernel's own evaluation, for example with the term `⟨42, rfl⟩` or `⟨42, by decide +kernel⟩`.
Programs defined by structural recursion reduce in the kernel. Those defined by well-founded
recursion may not, if their recursion passes through proofs that do not reduce; `List.mergeSort`
of the prelude is one.

A node MAY bound the time, memory and size of elaboration, and MAY reject a construction that
exceeds its bounds, even though the construction satisfies its goal. A node MUST NOT accept a
construction that does not satisfy its goal.

## 6. Identity

This section defines the identity function of this language ([REUSE], Section 2.2). Goals whose
`spec`s Lean elaborates to the same type have the same identity hash, whatever the names of their
bound variables and universe parameters, and however they write the type: with whatever notation,
parentheses and spacing, and with the coercions and instances that elaboration fills in made
explicit or not. Four notational definitions are also unfolded (Section 6.2).

### 6.1. The Elaborated Type

The **elaborated type** of a well-formed goal whose `spec_lang` is `lean4@<version>` is the type
`T`, and the list of universe parameters `P`, of the definition `sha256_identity` that the
release `<version>` of Lean 4 adds to its environment when it elaborates the module formed of the
declarations of the goal's cited constructions, followed by

```
def sha256_identity : <spec> := sorry
```

The cited constructions of a goal are those in its `context` and, recursively, the constructions
that they cite, and their declarations are in the form and order of Section 4. A goal with an empty
`context` has none. Elaboration is as Section 5 elaborates a module: as a file with no `import`
command, and with every option at its default value. `T` is a closed expression of Lean's kernel,
with no metavariable and no free variable, and `P` names, in order, each universe parameter that `T`
mentions.

A goal has no elaborated type if elaboration reports an error, for example because the `spec` is
not a type, or if a cited construction is partial. Such a goal has no identity key, and its
identity hash is its content hash ([REUSE], Section 2.2).

Note: The name `sha256_identity` cannot occur in a well-formed `spec`, in which the bytes
`sha256_` begin a citation and are followed by a digest (Section 3.5). `sorry` does not change the
definition's type.

Note: A goal that cites a construction has a `T` that refers to it by its name, which contains its
content hash. Goals that cite different constructions therefore have different identity hashes,
even if the constructions are equal as Lean values.

### 6.2. Keys

The **key** of each universe level and expression of `T` is the SHA-256 digest [FIPS180-4] of the
encoding, in the profile of [CORE], Section 2, of an array that this section gives for it, in
which each key is a byte string of 32 bytes.

A **name** is not hashed. It is an array of its components, from the root: a text string for each
string component, and an unsigned integer for each numeric component. The anonymous name is the
empty array. For example, the name `LT.lt` is `["LT", "lt"]`.

The key of a universe level is that of:

| Level | Array |
|---|---|
| `zero` | `["zero"]` |
| `succ l` | `["succ", key of l]` |
| `max a b` | `["max", key of a, key of b]` |
| `imax a b` | `["imax", key of a, key of b]` |
| `param n` | `["param", i]`, where `i` is the position of `n` in `P`, from 0 |

The key of an expression other than an application is that of:

| Expression | Array |
|---|---|
| `bvar i` | `["bvar", i]` |
| `sort l` | `["sort", key of l]` |
| `const n us` | `["const", name n, [key of each level of us, in order]]` |
| `forallE n t b bi` | `["forall", key of t, key of b]` |
| `lam n t b bi` | `["lam", key of t, key of b]` |
| `letE n t v b nd` | `["let", key of t, key of v, key of b]` |
| `lit (natVal k)` | `["nat", k in decimal, with no leading zero, as a text string]` |
| `lit (strVal s)` | `["str", s]` |
| `proj n i e` | `["proj", name n, i, key of e]` |
| `mdata m e` | none: its key is the key of `e` |

The names `n` and binder information `bi` of `forallE`, `lam` and `letE`, the flag `nd` of
`letE`, and the metadata `m` of `mdata` are not part of any key.

An application `e` is `f a1 ... an`, for some `n` of at least 1, where `f` is not an application.
Its key is:

1. if `f` is `const Not []` and `n` is 1: the key of `["forall", key of a1, F]`;
2. if `f` is `const Ne [u]` and `n` is 3: the key of `["forall", E, F]`, where `E` is the key of
   the application `const Eq [u] a1 a2 a3`;
3. if `f` is `const GT.gt [u]` and `n` is 4: the key of the application
   `const LT.lt [u] a1 a2 a4 a3`;
4. if `f` is `const GE.ge [u]` and `n` is 4: the key of the application
   `const LE.le [u] a1 a2 a4 a3`;
5. otherwise, the key of `["app", key of f a1 ... a(n-1), key of an]`, where
   `f a1 ... a(n-1)` is `f` if `n` is 1.

Here `F` is the key of `const False []`, and the key of each application is itself given by these
rules.

Note: Each of rules 1 to 4 replaces a definition of Lean's prelude, applied to all its arguments,
by its body: `¬ p` by `p → False`, `a ≠ b` by `a = b → False`, `a > b` by `b < a`, and `a ≥ b` by
`b ≤ a`. Both sides are the same type to the kernel. The type of a `forallE` is not under its
binder, so the arguments keep their bound variables. No other definition is unfolded.

Note: Bound variables are de Bruijn indices in the kernel, so their names are not part of `T`.
Universe parameters are identified by position, so `∀ (α : Type u), α → α` and
`∀ (α : Type v), α → α` have the same key.

### 6.3. Identity Key

The identity key of a goal with an elaborated type is the encoding, in the profile of [CORE],
Section 2, of the array

```
["lean4/identity", spec_lang, key of T]
```

where `spec_lang` is the goal's `spec_lang`. Its identity hash is the SHA-256 digest of its
identity key, encoded as a hash ([REUSE], Section 2.2).

The vectors of `vectors/lean4-identity.json` give elaborated types, as Lean writes them in the
format of `lean4export` [LEAN4EXPORT], and their identity hashes.

Note: Only `T` and the levels and expressions it reaches are part of its key. An export of `T` can
hold other entries, for example the types and values of the declarations that `T` refers to, and
they do not change the key.

Note: Two goals with the same identity hash are stated by the same type, so a construction for one
is in most cases a construction for the other. A term can still depend on how its goal is written,
for example on a bound variable's name through a tactic such as `intro`, so a construction found
through `reuse/v1` is checked against the requester's own goal ([REUSE], Section 5).

Note: Computing an identity key requires Lean. A node that cannot elaborate a goal, for example
within the bounds it sets (Section 5), cannot index or look up that goal by identity.

## 7. Kernel Exports

Note: This section is informative.

Elaboration runs the proposer's tactics and macros, and its result is trusted only once a kernel
has checked it. A checker may export the elaborated module in the format of `lean4export` and
check the export with an independent kernel, such as nanoda. An export is derived from the
module, so it is not part of any content hash, and a node that receives one from another node can
regenerate it from the source to compare. An extension may define how an export travels with a
construction; this document defines none.

## 8. Security Considerations

**Elaboration runs code.** Elaborating a module runs tactics, macros and other metaprograms that
the term contains or invokes. A node should elaborate in a sandbox with no network access and no
access to its own data, and with bounds on time and memory (Section 5).

**Trust in the elaborator.** Lean's elaborator is large. A node should accept a construction only
on the verdict of a kernel, preferably checking an export with a second, independent kernel
(Section 7), and should record which checker accepted each construction ([CORE], Section 11).

**Axioms.** An accepted construction may assume only the axioms of Section 5. A node that permits
fewer, for example one that refuses `Classical.choice`, may impose its own policy, but then
rejects constructions that satisfy their goals.

**References in comments.** A term that mentions a name in a comment is not well-formed unless the
name is declared in `holes` or `deps` (Section 3.5). Producers should write names only where they
are used.

## 9. References

### 9.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[LEAN]
: The Lean 4 releases, <https://github.com/leanprover/lean4/releases>.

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

### 9.2. Informative References

[LEAN4EXPORT]
: The exporter of Lean 4 environments, <https://github.com/leanprover/lean4export>.
