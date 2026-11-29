# Cronch Federation Protocol: Lean 4 (`lean4`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `lean4`, the language definition ([CORE], Section 7) under which goals are
propositions of Lean 4 and constructions are their proofs. A specification and a term are Lean
source. A construction names each construction it cites, and each of its holes, by a name derived
from the content hash, so that a node without Lean can read both from the term's bytes.
Composition declares each of them as a theorem before the construction's own, and acceptance is
Lean's: the module so formed elaborates, the kernel accepts it, and it assumes no axiom beyond
Lean's three.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the three things that [CORE], Section 7, requires of a language
definition: the encoding of specifications and terms (Section 3), composition (Section 4) and
acceptance (Section 5). It defines no normalization procedure, so `reuse/v1` does not apply to
goals in this language, and no definitions: a goal's `context` is empty (Section 3.2).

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

Name
: The Lean identifier by which a term refers to a hole or to a cited construction (Section 3.4).

Module
: The Lean source that composition produces, and that acceptance checks (Section 4).

Well-formed
: Of a goal or construction: meeting every requirement of Section 3. Only well-formed objects
  are composed or checked.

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

A goal's `spec` is the Lean text of a single term whose type is a proposition: the statement of a
theorem, as it is written after the colon in `theorem t : <spec> := …`. It MUST NOT contain the
bytes `sha256_`, since a goal cannot yet refer to a construction or to a hole. Its `context` MUST
be empty.

Note: A later version of this document may define definitions, such as a library of Lean modules
that a goal imports, and allow a goal's `context` to name them. A goal with an empty `context`
keeps its meaning under that version.

### 3.3. Constructions

A construction's `term` is the Lean text of a single term: the proof, as it is written after
`:=` in `theorem t : <spec> := <term>`. It may be a tactic block, such as `by simp`.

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

The references of a term are found in its bytes, with no Lean toolchain. Each occurrence of the
bytes `sha256_` in the term is a reference:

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

The **cited** constructions are those in the `deps` of `C`, of a construction in the filling, or,
recursively, of a cited construction. The module has one **declaration** for each of the
following, where `<digest>` is a digest (Section 3.4) and a line feed follows `:=`:

1. for `C` and for each cited construction, `theorem sha256_<digest> : <spec> :=` and the
   construction's term, where `<digest>` is that of the construction's content hash and `<spec>`
   is the `spec` of its goal;
2. for each goal that is a hole of `C`, of a construction in the filling or of a cited
   construction, `theorem hole_sha256_<digest> : <spec> :=` and the term of the construction
   that the filling assigns to it, where `<digest>` is that of the goal's content hash and
   `<spec>` is the goal's `spec`.

A declaration **declares** its name, and **needs** the names of its term's references
(Section 3.5). The module is the declarations, each followed by two line feeds, in the following
order: of the declarations not yet placed whose needs have all been placed, the next is the one
whose name is least in bytewise order. Since every other declaration is needed by `C`'s,
directly or not, `C`'s is last.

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
is the theorems it cites, recursively, followed by its own.

## 5. Acceptance

A well-formed complete construction `C` satisfies its goal `G`, whose `spec_lang` is
`lean4@<version>`, if and only if, for the module `M` that composition forms for `C`:

1. the release `<version>` of Lean 4, elaborating `M` as a file with no `import` command, so that
   it imports only Lean's prelude, and with every option at its default value, reports no error;
2. Lean's parser reads `M` as exactly its declarations, one command each, with each `<spec>` the
   type of its theorem and each term its value. No spec or term may end its declaration and begin
   another command;
3. the kernel of that release accepts every declaration of `M`; and
4. the constant `sha256_<digest>` of `C`'s declaration depends on no axiom other than `propext`,
   `Quot.sound` and `Classical.choice`, as Lean's `#print axioms` reports.

A partial construction, together with a filling, satisfies its goal if and only if the same
conditions hold for the module that composition forms with that filling.

Note: Condition 4 excludes `sorryAx`, any axiom that a term or a cited construction declares, and
`Lean.ofReduceBool`, on which `native_decide` rests. Condition 2 means that a construction is one
theorem, and cannot add a command such as `axiom` or `set_option` to the module.

A node MAY bound the time, memory and size of elaboration, and MAY reject a construction that
exceeds its bounds, even though the construction satisfies its goal. A node MUST NOT accept a
construction that does not satisfy its goal.

## 6. Kernel Exports

Note: This section is informative.

Elaboration runs the proposer's tactics and macros, and its result is trusted only once a kernel
has checked it. A checker may export the elaborated module in the format of `lean4export` and
check the export with an independent kernel, such as nanoda. An export is derived from the
module, so it is not part of any content hash, and a node that receives one from another node can
regenerate it from the source to compare. An extension may define how an export travels with a
construction; this document defines none.

## 7. Security Considerations

**Elaboration runs code.** Elaborating a module runs tactics, macros and other metaprograms that
the term contains or invokes. A node should elaborate in a sandbox with no network access and no
access to its own data, and with bounds on time and memory (Section 5).

**Trust in the elaborator.** Lean's elaborator is large. A node should accept a construction only
on the verdict of a kernel, preferably checking an export with a second, independent kernel
(Section 6), and should record which checker accepted each construction ([CORE], Section 11).

**Axioms.** An accepted construction may assume only the axioms of Section 5. A node that permits
fewer, for example one that refuses `Classical.choice`, may impose its own policy, but then
rejects constructions that satisfy their goals.

**References in comments.** A term that mentions a name in a comment is not well-formed unless the
name is declared in `holes` or `deps` (Section 3.5). Producers should write names only where they
are used.

## 8. References

### 8.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[LEAN]
: The Lean 4 releases, <https://github.com/leanprover/lean4/releases>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3629]
: Yergeau, F., "UTF-8, a transformation format of ISO 10646", STD 63, RFC 3629, November 2003,
  <https://www.rfc-editor.org/info/rfc3629>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.
