# Cronch Federation Protocol: Verus (`verus`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `verus`, the language definition ([CORE], Section 7) under which goals are
the contracts of Rust functions, verified with Verus [VERUS]. A goal is a function's signature
and contract, with no body: an executable function's (`fn`) is the specification of a program,
and a proof function's (`proof fn`) the statement of a lemma. A construction is the function's
body. The specification functions (`spec fn`) that contracts mention are core definitions. Names
derived from content hashes let a node without Verus read the references of each object from its
bytes. Composition declares every function and definition involved in one Verus module, and
acceptance is Verus's: the module verifies. A program so accepted is ordinary Rust, which
compiles to native code or to WebAssembly.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the three things that [CORE], Section 7, requires of a language
definition: the encoding of specifications, terms and definitions (Section 3), composition
(Section 4) and acceptance (Section 5). It defines no identity function for `reuse/v1`, so a
goal's identity hash is its content hash ([REUSE], Section 2.2).

How a node produces terms, by search, a model or by hand, is outside the scope of this document,
as is the choice of checker ([CORE], Section 4.1).

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Verus text
: A string of bytes that meets the requirements of Section 3.1.

Program
: A construction for a goal whose `spec` begins with `fn(`: the body of an executable function.

Lemma
: A construction for a goal whose `spec` begins with `proof fn(`: the body of a proof function.

Name
: The Rust identifier by which an object refers to a hole, a cited construction or a definition
  (Section 3.5).

Word
: A maximal run of bytes of Verus text that are ASCII letters, ASCII digits or `_`.

Module
: The Rust source that composition produces, and that acceptance checks (Section 4).

Well-formed
: Of a goal, construction or definition: meeting every requirement of Section 3. Only
  well-formed objects are composed or checked.

## 2. Identifier

The `spec_lang` of a goal or definition in this language is `verus@` followed by the version of
a release of Verus [VERUS], as the release names itself, for example
`"verus@0.2026.11.02.8bf68ee"`. A release of Verus fixes the Rust toolchain it runs on, its
standard library `vstd`, and the SMT solver Z3 it uses, so the identifier fixes the whole checker.
Goals that differ only in the release have different content hashes, and a construction for one
does not satisfy the other.

## 3. Encoding

### 3.1. Verus Text

A specification, a term and the body of a definition are Verus text: a string of bytes that

1. is valid UTF-8 [RFC3629];
2. is not empty;
3. contains no control character other than U+0009 (tab) and U+000A (line feed);
4. neither begins nor ends with U+0009, U+000A or U+0020 (space);
5. does not contain the byte `#`; and
6. contains none of the following words: `admit`, `asm`, `assume`, `assume_specification`,
   `env`, `extern`, `global_asm`, `include`, `include_bytes`, `include_str`, `macro_rules`, `mod`,
   `naked_asm`, `option_env`, `unsafe` and `verus`.

Note: Rules 5 and 6 play the part of `lean4`'s rule on axioms, and are checked on the bytes, with
no toolchain. Rule 5 excludes every attribute, among them `#[verifier::external_body]`, which
trusts a function's contract without verifying its body, and
`#[verifier::exec_allows_no_decreases_clause]`, which turns off the checking of termination.
Rule 6 excludes Verus's unverified assumptions (`assume`, `admit`, `assume_specification`), code
that Verus does not verify (`unsafe`, `extern`, inline assembly), macros that read the checking
node's files or environment when the module is compiled (`include`, `env` and their variants), and
the means to define macros, modules or a second `verus!` block. A word inside a comment or a string
literal counts too, as a reference does (Section 3.6).

### 3.2. Goals

A goal's `spec` is the Verus text of a function's signature and contract, with no name and no
body. It begins with `fn(` for a program, or with `proof fn(` for a lemma, followed by the
function's parameters, its return type if it has one, and its `requires`, `ensures` and
`decreases` clauses, if any:

```
fn(v: Vec<u64>) -> (r: Vec<u64>)
    ensures
        r@.len() == v@.len(),
        sha256_<digest>(r@),
```

A `spec` may cite definitions, by the names of Section 3.5, and MUST NOT refer to a hole. The
digests of its citations (Section 3.6) MUST be exactly those of the hashes in the goal's
`context`, and each MUST be the content hash of a definition: a `spec` cannot cite a construction,
since a contract can only call specification functions.

Note: This version allows concrete types only: the keyword is followed directly by `(`, so a
function has no generic parameters. A later version can allow generic parameters, `fn<T: Ord>(`,
without changing the meaning or content hash of any goal valid under this one, since names are
inserted after the keyword (Section 4) and not before the parameters. Traits, structs and enums
would be further kinds of definition, distinguished by the keyword their `body` begins with, as
`spec fn` is here (Section 3.3).

Note: A goal asks for the value of a program at an input through a definition that specifies the
program, for example `fn() -> (y: u64) ensures y == sha256_<digest>(41)`, where the definition is
`spec fn(n: u64) -> u64 { n + 1 }`.

### 3.3. Definitions

A definition's `body` is the Verus text of a specification function, with no name: it begins
with `spec fn(`, followed by its parameters, its return type, its `decreases` clause if it has
one, and its body block:

```
spec fn(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}
```

A `body` may cite other definitions, and MUST NOT refer to a hole. The digests of its citations
MUST be exactly those of the hashes in the definition's `context`, and each MUST be the content
hash of a definition.

### 3.4. Constructions

A construction's `term` is the Verus text of the body of the function that its goal specifies: a
block, which begins with `{` and ends with `}`.

Every hole of a construction MUST have the `spec_lang` of the construction's goal, and MUST be
a well-formed goal. The term's references to holes (Section 3.6) MUST be exactly the holes in
`holes`. The term's citations MUST include every hash in `deps`, and every other citation MUST be
a hash in the `context` of the construction's goal: a term cites the constructions it calls and
the definitions it uses, and need not list in `deps` a definition that its goal's contract
mentions.

### 3.5. Names

The digest of a content hash is its 32 bytes after the multihash code and length ([CORE],
Section 3.2), written as 64 lowercase hexadecimal digits.

- A construction or a definition is cited by the name `sha256_` followed by the digest of its
  content hash.
- A hole is referred to by the name `hole_sha256_` followed by the digest of its goal's content
  hash.

Note: These are the names of `lean4` (spec/languages/lean4.md), and are valid Rust identifiers.

### 3.6. References

The references of a `spec`, a `body` or a term are found in its bytes. Each occurrence of the bytes
`sha256_` in it is a reference:

- a reference to a hole if the five bytes before it are `hole_`, and
- a citation otherwise.

The 64 bytes after each occurrence MUST be lowercase hexadecimal digits, and are the digest that
it refers to. An object may refer to a hole, or cite a construction or a definition, more than
once.

## 4. Composition

Composition forms the module that acceptance checks. Its inputs are a construction `C`, the cited
constructions and definitions (below), the goal of each construction, and a **filling**: an
assignment of a construction to each goal that is a hole of a construction in the composition. A
filling assigns one construction to each goal, which fills every hole with that goal ([CORE],
Section 4.2).

The **cited** constructions are the constructions in the `deps` of `C`, of a construction in the
filling, or of a cited construction, recursively. The **cited** definitions are the definitions in
those `deps`, those in the `context` of the goal of `C`, of a cited construction, of a construction
in the filling or of a hole, and those in the `context` of a cited definition, recursively.

A `spec` or `body` is its **keyword**, `fn`, `proof fn` or `spec fn`, followed by the rest of it.
Its **named** form with the name `N` is its keyword, a space, `N`, and the rest. For example,
`fn(n: u64) -> u64` named `sha256_ab…` is `fn sha256_ab…(n: u64) -> u64`.

The module has one **declaration** for each of the following, where `<digest>` is a digest
(Section 3.5):

1. for each cited definition, the named form of its `body`, with the name `sha256_<digest>` of its
   content hash;
2. for `C` and for each cited construction, the named form of the `spec` of its goal, with the
   name `sha256_<digest>` of the construction's content hash, a line feed, and the construction's
   term;
3. for each goal that is a hole of `C`, of a construction in the filling or of a cited
   construction, the named form of the goal's `spec`, with the name `hole_sha256_<digest>` of the
   goal's content hash, a line feed, and the term of the construction that the filling assigns
   to it.

A declaration **declares** its name, and **needs** the names of the references of its `spec` or
`body` and of its term (Section 3.6). The declarations are placed in the following order: of the
declarations not yet placed whose needs have all been placed, the next is the one whose name is
least in bytewise order. Since every other declaration is needed by `C`'s, directly or not, `C`'s
is last.

The module is the following bytes, then each declaration followed by two line feeds, in order,
then `}` and a line feed:

```
#![no_std]
extern crate alloc;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

```

Composition fails if:

- an object involved is not well-formed;
- the goal of a construction involved, or a definition involved, has a `spec_lang` other than
  that of `C`'s goal;
- a hash that Section 3 requires to name a definition names a construction, or the reverse;
- the filling assigns to a goal a construction for another goal, or lacks a construction for a
  hole; or
- no order exists, because the needs form a cycle.

Composition **with open holes** is the same, except that a filling may leave a hole **open** by
assigning it no construction, and composition does not fail for it. Each goal that is an open hole
has, in place of the declaration of item 3, `#[verifier::external_body]`, a line feed, the named
form of the goal's `spec` with the name `hole_sha256_<digest>` of its content hash, a line feed,
and `{ unimplemented!() }`. It needs the names of the citations of its `spec`. Where the filling
leaves no hole open, it forms exactly the module that composition forms.

Note: `#[verifier::external_body]` makes Verus assume a function's contract without verifying its
body. Section 3.1 excludes it from every object, so it appears only here, where composition
declares an assumption for each open hole, named by its goal.

Note: The module is a library crate with no standard library: it links only `core`, `alloc` and
`vstd`. Verus refuses a call to a function that has no Verus specification, such as one that reads
a file, so a program can perform no effect. Effects are the subject of `execution/v1`.

Note: A program and the lemmas about it compose naturally. A lemma's goal can state a property
of a definition, and a program's term can call the lemma, a cited construction or a hole, which
Verus verifies against the callee's contract and never its body.

A definition `D` has a module of its own, formed in the same way with `D` in place of `C`: its
inputs are `D` and the definitions it cites, which are those in the `context` of `D`, and those
in the `context` of a cited definition, recursively. Its declarations are those of item 1, for
`D` and for each definition it cites. Composition fails for it as it does for a construction.

## 5. Acceptance

A well-formed complete construction `C` satisfies its goal `G`, whose `spec_lang` is
`verus@<release>`, if and only if, for the module `M` that composition forms for `C`:

1. the release `<release>` of Verus, verifying `M` as a library crate (`--crate-type=lib`) with
   every option at its default value, reports no error; and
2. the parser of that release reads the `verus!` block of `M` as exactly its declarations, one
   function item each, with each named `spec` the signature and contract of its item and each term
   its body, and each named `body` of a definition one item.

A partial construction, together with a filling, satisfies its goal if and only if the same
conditions hold for the module that composition forms with that filling.

A partial construction, together with a filling that leaves some or all of its holes open,
satisfies its goal **relative to its holes** ([CORE], Section 7) if and only if the same conditions
hold for the module that composition with open holes forms with that filling.

A well-formed definition `D` is **verified** if and only if the same conditions hold for its own
module (Section 4). A construction whose module includes a definition that is not verified does
not satisfy its goal, since Verus reports the definition's errors in that module too. A node MAY
therefore refuse to store or serve a definition that is not verified.

Note: Verus checks the termination of every function by default: a recursive function, or a
loop, needs a `decreases` clause, and the attribute that turns this off is excluded (Section 3.1).
An accepted program therefore terminates on every input that meets its `requires` clause.

Note: A function's name is the digest of its own content hash, so no function can call itself:
in this version a program repeats with a loop, and a definition with a quantifier or a function of
`vstd`, such as `Seq::fold_left`. A later version can give a function a fixed name by which its own
text calls it, which composition replaces with its name.

Note: Condition 2 means that a construction is one function, and cannot close its body early to
add an item to the module, such as an `impl` or a second function with weaker checks.

Note: A goal that asks for the value of a program at an input (Section 3.2) is checked by Verus,
with the SMT solver, or with Verus's own interpreter through `assert(...) by (compute)`.

A goal is a **falsum goal** ([CORE], Section 7) if and only if its `spec` is the bytes
`proof fn() ensures false` and its `context` is empty.

A node MAY bound the time, memory and size of verification, and MAY reject a construction that
exceeds its bounds, even though the construction satisfies its goal. A node MUST NOT accept a
construction that does not satisfy its goal.

## 6. Security Considerations

**Trusted base.** Unlike `lean4`, whose kernel can check a proof independently of the elaborator,
an accepted construction is trusted on the verdict of Verus, the specifications of `vstd` and the
standard library that Verus trusts, and Z3. No proof certificate is produced for a second checker
to confirm. A node should record which checker accepted each construction ([CORE], Section 11),
and a node that requires an independent check should not accept goals in this language.

**Determinism.** Z3 is deterministic for a given version, input and resource limit, which the
release fixes. A construction that verifies close to the resource limit may be accepted by one
node and rejected by another, if the nodes run on different platforms. Producers should leave
margin.

**Verification runs code.** Verifying a module runs the Rust compiler's front end, which expands
macros. The words excluded by Section 3.1 rule out the standard macros that read files or the
environment, but a node should still verify in a sandbox with no network access and no access to
its own data, and with bounds on time and memory (Section 5).

**Running a program.** Running an accepted program compiles it with the Rust compiler of the
release, which is then trusted to preserve the verified behavior. The program can be compiled to
native code or to WebAssembly.

**References in comments.** A term that mentions a name or an excluded word in a comment is not
well-formed (Sections 3.1 and 3.6). Producers should write names only where they are used.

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

[VERUS]
: The Verus releases, <https://github.com/verus-lang/verus/releases>.
