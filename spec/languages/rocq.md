# Cronch Federation Protocol: Rocq (`rocq`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `rocq`, the language definition ([CORE], Section 7) under which goals are
types of the Rocq Prover [ROCQ] (formerly Coq) and constructions are their terms: a goal that is a
proposition is constructed by a proof, and a goal that is a type of data by a program. A library
is a set of definitions, one for each of its source files. Composition writes one file for each
object, and a construction is accepted when Rocq compiles those files and its standalone checker,
`rocqchk`, re-checks the result and finds that it rests on no axiom.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the three things that [CORE], Section 7, requires of a language
definition: the encoding of specifications, terms and definitions (Section 3), composition
(Section 4) and acceptance (Section 5). It defines no identity function: under `reuse/v1`, the
identity hash of a goal in this language is its content hash ([REUSE], Section 2.2).

How a node produces terms, by tactics, search or a model, is outside the scope of this document,
as is how a node runs a program, for example by extraction to OCaml [EXTRACTION].

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Release
: A release of the Rocq Prover [ROCQ], named by its version, for example `9.3.0`.

File
: A Rocq source file, named by a path relative to the directory that composition forms
  (Section 4).

Library file
: A definition of this language: the text of one source file of a library, and its logical path
  (Section 3.5).

Full stop
: The byte `.` followed by U+0009 (tab), U+000A (line feed) or U+0020 (space). Rocq ends a
  sentence, the unit of its input, at a full stop or at a `.` that ends its input [ROCQ-LEX].

Well-formed
: Of a goal, construction or definition: meeting every requirement of Section 3. Only
  well-formed objects are composed or checked.

## 2. Identifier

The `spec_lang` of a goal or definition in this language is `rocq@` followed by a release, as the
release names itself, for example `"rocq@9.3.0"`. A release fixes Rocq's kernel, its checker
`rocqchk`, the libraries it ships, `Corelib` and `Ltac2`, and the plugins it ships, such as `ltac`,
`ltac2`, `micromega` and `ssreflect`. Goals that differ only in the release have different content
hashes, and a construction for one does not satisfy the other.

Note: The standard library, `Stdlib`, is not part of a release since Rocq 9.0. It is a library like
any other here (Section 3.5).

## 3. Encoding

### 3.1. Rocq Text

A specification and a term are Rocq text: a string of characters that

1. is not empty;
2. contains no control character other than U+0009 (tab) and U+000A (line feed);
3. neither begins nor ends with U+0009, U+000A or U+0020 (space);
4. contains no full stop; and
5. does not end with `.`.

Note: Rules 4 and 5 mean that a specification or a term is part of one sentence, the one that
composition writes around it (Section 4), and cannot end it to begin another, such as `Axiom` or
`Unset Guard Checking`. They are checked on the bytes, with no toolchain. A qualified name such as
`Nat.add`, or a projection such as `x.(f)`, has no full stop. A full stop in a comment or a string
literal is refused too, as a reference is counted there (Section 3.7).

### 3.2. Source Form

A `spec` or `term` is Rocq text, or the typed form ([CORE], Section 7.1):

```cddl
rocq-source = {
  "type": "rocq/source",
  "imports": [+ hash],
  "text": tstr,
}
```

`imports`
: The content hashes of the library files (Section 3.5) whose modules the text imports, in the
  order in which they are imported, with no repetition.

`text`
: Rocq text.

Rocq text alone is the same as a `rocq/source` with no imports, which is why `imports` MUST NOT be
empty: an item has one encoding.

### 3.3. Goals

A goal's `spec` is a type, as written after `:=` in `Definition g := <spec>.`: a proposition, such
as `forall n : nat, n + 0 = n`, or a type of data, such as `{ y : nat | y = sha256_<digest> 41 }`.

The `spec` MUST NOT refer to a hole. Its citations (Section 3.7) MUST be content hashes of
constructions, and its imports content hashes of definitions. The goal's `context` MUST be exactly
its imports and its citations.

### 3.4. Constructions

A construction's `term` is a term of its goal's type, as written after `:=` in
`Definition c : <type> := <term>.`: a proof, or a program. It may be a tactic block, written
`ltac:(<tactic>)`.

Every hole of a construction MUST have the `spec_lang` of the construction's goal, and MUST be
a well-formed goal. The term's references to holes MUST be exactly the holes in `holes`. Every
import of the term MUST be in `deps`, and every citation of the term in `deps` or in the `context`
of its goal. Every hash in `deps` MUST be an import or a citation of the term.

Note: A term sees the imports of its goal (Section 4), so it lists only the further imports it
needs.

### 3.5. Definitions

A definition is a library file. Its `body` is the typed form:

```cddl
rocq-file = {
  "type": "rocq/file",
  "path": tstr,
  "text": tstr,
}
```

`path`
: The file's logical path: two or more identifiers joined by `.`, such as
  `Stdlib.Arith.PeanoNat`. Each identifier is an ASCII letter followed by zero or more ASCII
  letters, ASCII digits and `_`. The first identifier MUST NOT be `Corelib` or `Ltac2`, the
  libraries that a release ships.

`text`
: The contents of the source file, as Rocq reads it: any Rocq commands, such as `Inductive`,
  `Notation` or `Require`. It MUST NOT be empty, MUST contain no control character other than
  U+0009 and U+000A, and MUST NOT contain the bytes `sha256_`.

A definition's `context` holds the library files that its text requires, directly. A definition
cites no construction.

Note: A library is imported file by file, and a check loads only the files it reaches, so one
object per file is lazy at the granularity at which Rocq itself loads libraries. The path is the
one by which a file of the library requires another, for example
`From Stdlib Require Import PeanoNat.`, so library text needs no change. A file of a library that
loads a plugin the release does not ship, such as MathComp's use of Hierarchy Builder, is not
accepted (Section 5), and needs a later version of this document that names its plugins.

### 3.6. Names

The digest of a content hash is its 32 bytes after the multihash code and length ([CORE],
Section 3.2), written as 64 lowercase hexadecimal digits.

- A construction is cited by the name `sha256_` followed by the digest of its content hash.
- A hole is referred to by the name `hole_sha256_` followed by the digest of its goal's content
  hash.
- Composition names the type that a goal states `goal_sha256_` followed by the digest of the
  goal's content hash.

Note: These are the names of `lean4` (spec/languages/lean4.md), and are valid Rocq identifiers.
A text cannot name a goal's type: under Section 3.7, `goal_sha256_<digest>` cites the construction
`sha256_<digest>`, which does not exist. It has no need to, since Rocq unfolds the name when it
checks a term against it.

### 3.7. References

The references of a text are found in its bytes, encoded in UTF-8 [RFC3629]. Each occurrence of
the bytes `sha256_` in it is a reference:

- a reference to a hole if the five bytes before it are `hole_`, and
- a citation otherwise.

The 64 bytes after each occurrence MUST be lowercase hexadecimal digits, and are the digest that
it refers to. A text may refer to a hole, or cite a construction, more than once.

## 4. Composition

Composition forms the files that acceptance checks. Its inputs are a construction `C`, the cited
constructions and definitions (below), the goal of each construction, and a **filling**: an
assignment of a construction to each goal that is a hole of a construction in the composition. A
filling assigns one construction to each goal, which fills every hole with that goal ([CORE],
Section 4.2).

The **cited** constructions are those cited by the `spec` of the goal of `C`, by the term of `C`,
of a construction in the filling or of a cited construction, by the `spec` of a hole or of a
cited construction's goal, recursively. The **cited** definitions are the imports of each of those
`spec`s and terms, and the definitions in the `context` of a cited definition, recursively.

Each file is a sequence of lines, each ending with a line feed. A file `R` **requires** `X`, the
logical path of a file, with the line `Require Import X.` The logical path of the file
`a/b/c.v` is `a.b.c`, and the files are:

1. for each cited definition, the file whose path is its `path` with each `.` replaced by `/`,
   followed by `.v`, and whose contents are its `text`;
2. for each goal `G` that is the goal of `C`, of a cited construction, or a hole, the file
   `goal_sha256_<g>.v`, where `<g>` is the digest of `G`'s content hash, made of:
   1. a line requiring the `path` of each import of `G`'s `spec`, in order;
   2. a line requiring `sha256_<d>` for each citation of the `spec`, in bytewise order of name;
   3. `Definition goal_sha256_<g> :=` and a line feed, then the text of the `spec`, `.` and a line
      feed;
3. for `C` and each cited construction `X`, whose goal is `G`, the file `sha256_<x>.v`, where `<x>`
   is the digest of `X`'s content hash, made of:
   1. a line requiring the `path` of each import of `G`'s `spec`, in order, then of each import of
      `X`'s term, in order;
   2. a line requiring `goal_sha256_<g>`;
   3. a line requiring each name that `X`'s term refers to (Section 3.7), in bytewise order;
   4. `Definition sha256_<x> : goal_sha256_<g> :=` and a line feed, then the text of `X`'s term,
      `.` and a line feed;
4. for each goal `H` that is a hole of `C`, of a cited construction or of a construction in the
   filling, the file `hole_sha256_<h>.v`, where `<h>` is the digest of `H`'s content hash, formed
   as in item 3 with `hole_sha256_<h>` in place of `sha256_<x>`, `H` as the goal and the term of
   the construction that the filling assigns to `H`.

A file **needs** each logical path that it requires. The files are placed in the following order:
of the files not yet placed whose needs have all been placed, the next is the one whose path is
least in bytewise order. Since every other file is needed by the file of `C`, directly or not, it
is last. What composition forms is the files, in order, each with its path and its contents.

Composition fails if:

- an object involved is not well-formed;
- the goal of a construction involved, or a definition involved, has a `spec_lang` other than
  that of `C`'s goal;
- a hash that Section 3 requires to name a definition names a construction, or the reverse;
- two definitions involved have the same `path`;
- the filling assigns to a goal a construction for another goal, or lacks a construction for a
  hole; or
- no order exists, because the needs form a cycle.

Composition **with open holes** is the same, except that a filling may leave a hole **open** by
assigning it no construction, and composition does not fail for it. The file of a goal `H` that
is an open hole is, in place of that of item 4, a line requiring `goal_sha256_<h>`, then the line
`Axiom hole_sha256_<h> : goal_sha256_<h>.` Where the filling leaves no hole open, it forms exactly
the files that composition forms.

Note: Only composition writes `Axiom`, since Section 3.1 keeps every object to one sentence, and
it names each one by its goal, so the holes that a construction leaves open are exactly the axioms
that its check reports.

Note: Each goal is a definition in a file of its own, which requires only what the goal names.
So a goal states the same type in every composition, and a construction cannot change what it
means, for example by importing a notation or a canonical structure before it. A construction is
checked against the name of that type, which Rocq unfolds as it needs.

A definition `D` has files of its own, formed in the same way with `D` in place of `C`: they are
the files of item 1, for `D` and for each definition it cites, which are those in the `context`
of `D`, recursively. Composition fails for them as it does for a construction.

For example, a construction `C` of the goal `G` below, with the hole `H` open:

```
G:  spec_lang "rocq@9.3.0"   spec "forall n : nat, n + 0 = n"                    context []
H:  spec_lang "rocq@9.3.0"   spec "forall k : nat, k + 0 = k -> S k + 0 = S k"   context []
C:  goal G   holes [H]   deps []
    term "fun n => nat_ind (fun k => k + 0 = k) eq_refl hole_sha256_<h> n"
```

forms these four files, with the digests abbreviated:

```coq
(* goal_sha256_<g>.v *)
Definition goal_sha256_<g> :=
forall n : nat, n + 0 = n.

(* goal_sha256_<h>.v *)
Definition goal_sha256_<h> :=
forall k : nat, k + 0 = k -> S k + 0 = S k.

(* hole_sha256_<h>.v *)
Require Import goal_sha256_<h>.
Axiom hole_sha256_<h> : goal_sha256_<h>.

(* sha256_<c>.v *)
Require Import goal_sha256_<g>.
Require Import hole_sha256_<h>.
Definition sha256_<c> : goal_sha256_<g> :=
fun n => nat_ind (fun k => k + 0 = k) eq_refl hole_sha256_<h> n.
```

`vectors/rocq.json` gives this composition in full, with the files in order: the two goals' files come first, in the order of their digests, then the hole's, then `C`'s.

## 5. Acceptance

The **check** of files that composition forms, for a release `<release>` and a file `T` among them,
is the following, run in a directory `R` that holds those files and nothing else:

1. the command `rocq compile -Q R ""` of the release, with no other option and with no load path
   other than `R` and the libraries that the release ships, compiles each file, in order, without
   error; and
2. the command `rocqchk -o -Q R ""` of the release, run on the logical path of `T`, accepts it,
   and its summary of what `T` rests on reports that `Set` is predicative, that rewrite rules are
   not allowed, and none of the following: an axiom, a constant or inductive type that relies on
   type-in-type, one that relies on unsafe (co)fixpoints, and an inductive type whose positivity
   is assumed.

A well-formed complete construction `C` satisfies its goal `G`, whose `spec_lang` is
`rocq@<release>`, if and only if the check of the files that composition forms for `C`, for
`<release>` and `C`'s file, succeeds.

A partial construction, together with a filling, satisfies its goal if and only if the same holds
for the files that composition forms with that filling.

A partial construction, together with a filling that leaves some or all of its holes open,
satisfies its goal **relative to its holes** ([CORE], Section 7) if and only if the same holds for
the files that composition with open holes forms with that filling, except that the summary of
condition 2 may report the axioms `hole_sha256_<h>` of the open holes, and no other.

A well-formed definition `D` is **accepted** ([CORE], Section 4) if and only if the check of its
own files, for its release and `D`'s file, succeeds. A construction whose files include a
definition that is not accepted does not satisfy its goal, since the definition's file fails the
same check there. A node MAY therefore refuse to store or serve a definition that is not
accepted.

Note: Condition 1 runs Rocq's elaborator, its tactics, and its kernel, with `vm_compute` and
`native_compute`. Condition 2 loads the compiled files and checks every definition in them again,
without any of those, so a proof that relies on `native_compute`, which trusts the OCaml compiler
as Lean's `native_decide` does, is checked again by plain reduction. Its summary is computed from
what the files declare, so it reports an axiom however the text arrived at it. `rocqchk` reuses
most of the kernel's code: it is a second check, not a second implementation.

Note: No axiom is allowed. `lean4` allows three because Lean's prelude declares them, and a
release of Rocq declares none in the libraries it loads by default. A goal that rests on a
principle that Rocq does not prove states it as a hypothesis, for example
`(forall P : Prop, P \/ ~ P) -> Q`. A library file that declares an axiom, such as `Stdlib`'s
`Classical_Prop` or `Reals`, is not accepted.

Note: The summary of `rocqchk` also lists the inductive types that rely on indices not mattering.
That is the default theory of Rocq, which `Corelib`'s `eq` relies on, and not a check that a text
turns off, so acceptance does not look at it.

Note: Rocq checks the termination of every fixpoint, and the summary reports one whose check was
turned off. An accepted program therefore terminates on every input.

A node MAY bound the time, memory and size of a check, and MAY reject a construction that exceeds
its bounds, even though the construction satisfies its goal. A node MUST NOT accept a
construction that does not satisfy its goal.

## 6. Security Considerations

**Compiling runs code.** `rocq compile` runs tactics, and the plugins that the release ships, and
a library file may run commands that read or write files, such as `Load` or `Extraction`. A node
should compile in a sandbox with no network access and no access to its own data, with `R` as
the only directory it can read or write besides the release, and with bounds on time and memory.

**Trust in the checker.** A node should accept a construction only on the verdict of both
conditions of Section 5, and should record which release checked each construction ([CORE],
Section 11). An independent implementation of Rocq's kernel, such as MetaRocq's verified checker
[METAROCQ], is a stronger second check where a node has one.

**Programs.** Running a program outside Rocq, for example after extraction to OCaml [EXTRACTION],
trusts extraction and the compiler, which acceptance does not involve.

**Size.** A node may bound the number and size of files and the time of a check, and refuse a
construction beyond its bounds.

## 7. References

### 7.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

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

[ROCQ]
: The Rocq Prover releases, <https://rocq-prover.org/releases>.

[ROCQ-LEX]
: The Rocq Prover reference manual, "Lexical conventions",
  <https://rocq-prover.org/doc/v9.3/refman/language/core/basic.html#lexical-conventions>.

### 7.2. Informative References

[EXTRACTION]
: The Rocq Prover reference manual, "Program extraction",
  <https://rocq-prover.org/doc/v9.3/refman/addendum/extraction.html>.

[METAROCQ]
: The MetaRocq project, <https://metarocq.github.io/>.
