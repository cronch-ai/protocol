# Cronch Federation Protocol: Rocq (`rocq`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `rocq`, the language family ([CORE], Section 4.1) under which goals are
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

This document specifies the family's forms and its languages (Sections 2 and 3), and what its
checkers decide ([CORE], Section 7): composition (Section 4) and acceptance (Section 5). It defines no identity function: under `reuse/v1`, the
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

## 2. Language

This document defines the language family `rocq`: a language family object ([CORE], Section 4.1)
whose `name` is `"rocq"` and whose `forms` are the bytes of `spec/languages/rocq.cddl`. A language
of `rocq` is a language object whose `family` links to it and whose `prelude` names the libraries
a release of Rocq ships, `Corelib` and `Ltac2`, and its plugins, such as `ltac`, `ltac2`,
`micromega` and `ssreflect`, by the git tree ids of the release's `theories` and `plugins`
directories:

```cddl
rocq-prelude = { "type": "rocq/prelude", "theories": tstr, "plugins": tstr }
```

A release that changes them makes a new language; one that changes only Rocq's kernel or its
checker `rocqchk` is a new checker of the same language. `vectors/rocq.json` gives the content
hashes of the family and of the language of release `9.3.0`, whose trees are
`ee16b4a05d720d9f8a8a358507d545d94c777284` and `012a36b0080080ff17f24c2b2690a0e307b2f56d`.

A release of Rocq, as it names itself, for example `9.3.0`, is a checker of its language ([CORE],
Section 7). A release is named wherever acceptance (Section 5) runs it, never in an object. Each
reader chooses which releases it trusts, and a disagreement between two shows as two check
receipts with different results.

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

A `spec` or `term` is a form ([CORE], Section 7.1):

```cddl
rocq-source = {
  "type": "rocq/source",
  "imports": [* link],
  "text": tstr,
  "links": [* reference],
}

reference = ["goal", link] / ["value", link, link]
```

`imports`
: Links to the library files (Section 3.5) whose modules the text imports, in the order in which
  they are imported, with no repetition.

`text`
: Rocq text.

`links`
: The references that the text makes (Section 3.7), in strictly ascending order of their
  encodings, and therefore without repetition. `["goal", g]` cites the goal `g`, and
  `["value", c, g]` the construction `c`, by its value, as a construction of the goal `g`.

### 3.3. Goals

A goal's `spec` is a type, as written after `:=` in `Definition g := <spec>.`: a proposition, such
as `forall n : nat, n + 0 = n`, or a type of data, such as `{ y : nat | y = <name> 41 }`.

Its `links` MUST NOT cite a goal: a statement names programs by value.

### 3.4. Constructions

A construction's `term` is a term of the type of the goal it is checked against, as written after
`:=` in `Definition c : <type> := <term>.`: a proof, or a program. It may be a tactic block,
written `ltac:(<tactic>)`. The goals it cites are its holes ([CORE], Section 4.3), and must be in
the same language.

Note: A term sees the imports of its goal (Section 4), so it lists only the further imports it
needs.

### 3.5. Definitions

A definition is a library file. Its `body` is the typed form:

```cddl
rocq-file = {
  "type": "rocq/file",
  "path": tstr,
  "text": tstr,
  "requires": [* link],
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
  U+0009 and U+000A, and MUST NOT contain the bytes `bafyrei`.

`requires`
: Links to the library files that its text requires, directly, in strictly ascending order of
  their encodings.

A definition cites no goal and no construction.

Note: A library is imported file by file, and a check loads only the files it reaches, so one
object per file is lazy at the granularity at which Rocq itself loads libraries. The path is the
one by which a file of the library requires another, for example
`From Stdlib Require Import PeanoNat.`, so library text needs no change. A file of a library that
loads a plugin the release does not ship, such as MathComp's use of Hierarchy Builder, is not
accepted (Section 5), and needs a later version of this document that names its plugins.

### 3.6. Names

The name of an object is the text representation of its content hash ([CORE], Section 3.2): 59
characters that begin with `bafyrei`. A text writes each reference as the name of the object it
names: `["value", c, g]` as the name of `c`, and `["goal", g]` as the name of `g`, which is the name
of a proof of `g` that composition declares. Composition names the type that a goal states `goal_`
followed by the goal's name.

Note: These are valid Rocq identifiers. A text cannot name a goal's type, since a name in a text
cannot continue an identifier (Section 3.7). It has no need to, since Rocq unfolds the name when it
checks a term against it.

### 3.7. References

The names of a text are found in its bytes, encoded in UTF-8 [RFC3629]. Each occurrence of the
bytes `bafyrei` in it begins a name.

The 59 bytes that begin at each occurrence MUST be the text representation of a content hash, and
the byte before it, if any, MUST NOT be an ASCII letter or digit, `_` or `'`, so that a name never
ends a longer identifier. The form's `links` MUST hold exactly one reference for each distinct
name, whose first link has that content hash. A text may use a name more than once.

## 4. Composition

Composition forms the files that acceptance checks. Its inputs are a construction `C`, the goal
`G` it is checked against, and a **filling**, which assigns to some cited goals a construction
each, and leaves the others **open**. A filling that leaves every cited goal open is **empty**, and
one that assigns a construction to every goal that the objects involved cite is **closed**.

The objects involved are `C` and `G`, and, recursively, each object that the `links`, `imports`
or `requires` of an object involved name, and each construction that the filling assigns to a
cited goal involved.

Each file is a sequence of lines, each ending with a line feed. A file `R` **requires** `X`, the
logical path of a file, with the line `Require Import X.` The logical path of the file
`a/b/c.v` is `a.b.c`, and the files are:

1. for each definition involved, the file whose path is its `path` with each `.` replaced by `/`,
   followed by `.v`, and whose contents are its `text`;
2. for `G`, for the goal `g` of each `["value", c, g]` involved, and for each cited goal, the file
   `goal_<g>.v`, where `<g>` is the name of that goal's link, made of:
   1. a line requiring the `path` of each import of that goal's `spec`, in order;
   2. a line requiring each name that the `spec` uses, in bytewise order;
   3. `Definition goal_<g> :=` and a line feed, then the text of the `spec`, `.` and a line
      feed;
3. for `C`, checked against `G`, and for each construction `X` cited by `["value", X, g]`, checked
   against `g`, the file `<x>.v`, where `<x>` is the name of `X`'s link, and `g` is `G`
   for `C`, made of:
   1. a line requiring the `path` of each import of `g`'s `spec`, in order, then of each import of
      `X`'s term, in order;
   2. a line requiring `goal_<g>`;
   3. a line requiring each name that `X`'s term uses (Section 3.7), in bytewise order;
   4. `Definition <x> : goal_<g> :=` and a line feed, then the text of `X`'s term,
      `.` and a line feed;
4. for each cited goal `H` to which the filling assigns a construction, the file
   `<h>.v`, where `<h>` is the name of `H`'s link, formed as in item 3 with
   `<h>` in place of `<x>`, `H` as the goal and the term of that construction;
   and
5. for each cited goal `H` that the filling leaves open, the file `<h>.v`: a line
   requiring `goal_<h>`, then the line `Axiom <h> : goal_<h>.`

A file **needs** each logical path that it requires. The files are placed in the following order:
of the files not yet placed whose needs have all been placed, the next is the one whose path is
least in bytewise order. Since every other file is needed by the file of `C`, directly or not, it
is last. What composition forms is the files, in order, each with its path and its contents.

Composition fails if:

- an object involved is not well-formed;
- a goal or a definition involved has a `language` other than that of `G`;
- a reference names an object of the wrong kind;
- two definitions involved have the same `path`; or
- no order exists, because the needs form a cycle.

Note: Only composition writes `Axiom`, since Section 3.1 keeps every object to one sentence, and
it names each one by its goal, so the goals that a construction leaves open are exactly the axioms
that its check reports.

Note: Each goal is a definition in a file of its own, which requires only what the goal names.
So a goal states the same type in every composition, and a construction cannot change what it
means, for example by importing a notation or a canonical structure before it. A construction is
checked against the name of that type, which Rocq unfolds as it needs.

A definition `D` has files of its own, formed in the same way with `D` in place of `C`: they are
the files of item 1, for `D` and for each definition it `requires`, recursively. Composition fails for them as it does for a construction.

For example, a construction `C` checked against the goal `G` below, with the empty filling, in
which the goal `H` that it cites is open:

```
G:  language 42(rocq)   spec "forall n : nat, n + 0 = n"
H:  language 42(rocq)   spec "forall k : nat, k + 0 = k -> S k + 0 = S k"
C:  term "fun n => nat_ind (fun k => k + 0 = k) eq_refl <h> n"
    links [["goal", 42(H)]]
```

forms these four files, with each name abbreviated to `<g>`, `<h>` or `<c>`:

```coq
(* goal_<h>.v *)
Definition goal_<h> :=
forall k : nat, k + 0 = k -> S k + 0 = S k.

(* <h>.v *)
Require Import goal_<h>.
Axiom <h> : goal_<h>.

(* goal_<g>.v *)
Definition goal_<g> :=
forall n : nat, n + 0 = n.

(* <c>.v *)
Require Import goal_<g>.
Require Import <h>.
Definition <c> : goal_<g> :=
fun n => nat_ind (fun k => k + 0 = k) eq_refl <h> n.
```

`vectors/rocq.json` gives this composition in full. The files are in the order of Section 4: here
`goal_<h>` is less than `goal_<g>`, and `<h>`, which begins with `b`, is less than both.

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

A well-formed construction `C`, with a filling, meets the conditions for a goal `G`, under the
release `<release>` of Rocq, if and only if the check of the files that composition forms, for
`<release>` and `C`'s file, succeeds, except that the summary of condition 2 may report the
axioms `<h>` of the open cited goals, and no other.

`C` is **accepted** against `G` if the conditions hold with the empty filling: every goal it
cites is an assumption. This is satisfaction relative to its holes ([CORE], Section 7), and is
what a checker decides. `C` **satisfies** `G` if the conditions hold with a closed filling, each
of whose constructions is accepted against the goal it is assigned to.

A well-formed definition `D` is **accepted** ([CORE], Section 4.4) if and only if the check of its
own files, for a release and `D`'s file, succeeds. A construction whose files include a
definition that is not accepted is not accepted, since the definition's file fails the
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
