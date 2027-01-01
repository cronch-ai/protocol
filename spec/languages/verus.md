# Cronch Federation Protocol: Verus (`verus`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `verus`, the language family ([CORE], Section 4.1) under which goals are
the contracts of Rust functions, verified with Verus [VERUS]. A goal is a function's signature
and contract, with no body: an executable function's (`fn`) is the specification of a program,
and a proof function's (`proof fn`) the statement of a lemma. A construction is the function's
body. The specification functions (`spec fn`) that contracts mention are core definitions. Each
object carries its links beside its text, under names derived from them, so a node without Verus
reads them. Composition declares every function and definition involved in one Verus module, and
acceptance is Verus's: the module verifies. A program so accepted is ordinary Rust, which
compiles to native code or to WebAssembly.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the family's forms and its languages (Sections 2 and 3), and what its
checkers decide ([CORE], Section 7): composition (Section 4) and acceptance (Section 5). It defines no identity function for `reuse/v1`, so a
goal's identity hash is its content hash ([REUSE], Section 2.2).

How a node produces terms, by search, a model or by hand, is outside the scope of this document,
as is the choice of checker ([CORE], Section 7).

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
: The Rust identifier by which an object refers to a cited goal or a definition
  (Section 3.5).

Word
: A maximal run of bytes of Verus text that are ASCII letters, ASCII digits or `_`.

Module
: The Rust source that composition produces, and that acceptance checks (Section 4).

Well-formed
: Of a goal, construction or definition: meeting every requirement of Section 3. Only
  well-formed objects are composed or checked.

## 2. Language

This document defines the language family `verus`: a language family object ([CORE], Section 4.1)
whose `name` is `"verus"` and whose `forms` are the bytes of `spec/languages/verus.cddl`. A language
of `verus` is a language object whose `family` links to it and whose `prelude` names the standard
library `vstd` that a release of Verus [VERUS] ships, by the git tree id of its `source/vstd`
directory:

```cddl
verus-prelude = { "type": "verus/prelude", "vstd": tstr }
```

A goal in Verus names `vstd`'s functions and lemmas without a link, so `vstd` is the prelude: a
release that changes `vstd` makes a new language, and one that changes only its Rust toolchain or
Z3 is a new checker of the same language. `vectors/verus.json` gives the content hashes of the
family and of the language of release `0.2026.11.02.8bf68ee`, whose `vstd` is the tree
`63d4b2526a2957d848aa677fb6052cbd967bdea3`.

A release of Verus, as it names itself, for example `0.2026.11.02.8bf68ee`, is a checker of its
language ([CORE], Section 7): it fixes the Rust toolchain it runs on and the SMT solver Z3 it uses.
A release is named wherever acceptance (Section 5) runs it, never in an object. Each reader
chooses which releases it trusts, and a disagreement between two shows as two check receipts
with different results.

## 3. Encoding

### 3.1. Verus Text

A specification, a term and the body of a definition are each a form ([CORE], Section 7.1):

```cddl
verus-source = {
  "type": "verus/source",
  "text": tstr,
  "links": [* reference],
}

reference = ["goal", link] / ["def", link]
```

`text`
: Verus text, below.

`links`
: The references that the text makes (Section 3.6), in strictly ascending order of their
  encodings, and therefore without repetition. `["goal", g]` cites the goal `g`, and
  `["def", d]` the definition `d`.

Verus text is a string of bytes that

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
        <name>(r@),
```

A `spec` may cite definitions, by the names of Section 3.5, and MUST NOT cite a goal: a contract
can only call specification functions.

Note: This version allows concrete types only: the keyword is followed directly by `(`, so a
function has no generic parameters. A later version can allow generic parameters, `fn<T: Ord>(`,
without changing the meaning or content hash of any goal valid under this one, since names are
inserted after the keyword (Section 4) and not before the parameters. Traits, structs and enums
would be further kinds of definition, distinguished by the keyword their `body` begins with, as
`spec fn` is here (Section 3.3).

Note: A goal asks for the value of a program at an input through a definition that specifies the
program, for example `fn() -> (y: u64) ensures y == <name>(41)`, where the definition is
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

A `body` may cite other definitions, and MUST NOT cite a goal.

### 3.4. Constructions

A construction's `term` is the Verus text of the body of the function that the goal it is checked
against specifies: a block, which begins with `{` and ends with `}`.

A term may cite definitions, and goals in the same language. It calls a function, or uses a lemma,
by citing its goal: Verus verifies a call against the callee's contract alone. The goals it cites
are its holes ([CORE], Section 4.3).

### 3.5. Names

The name of an object is the text representation of its content hash ([CORE], Section 3.2): 59
characters that begin with `bafyrei`. A text writes each reference as the name of the object it
names: `["def", d]` as the name of `d`, and `["goal", g]` as the name of `g`.

Note: These are the names of `lean4` (spec/languages/lean4.md), and are valid Rust identifiers.

### 3.6. References

The names of a text are found in its bytes. Each occurrence of the bytes `bafyrei` in it begins
a name.

The 59 bytes that begin at each occurrence MUST be the text representation of a content hash, and
the byte before it, if any, MUST NOT be an ASCII letter or digit, `_` or `'`, so that a name never
ends a longer identifier. The form's `links` MUST hold exactly one reference for each distinct
name, whose link has that content hash. A text may use a name more than once.

## 4. Composition

Composition forms the module that acceptance checks. Its inputs are a construction `C`, the goal
`G` it is checked against, and a **filling**, which assigns to some cited goals a construction
each, and leaves the others **open**. A filling that leaves every cited goal open is **empty**, and
one that assigns a construction to every goal that the objects involved cite is **closed**.

The objects involved are `C` and `G`, and, recursively, each object that the `links` of an object
involved name, and each construction that the filling assigns to a cited goal involved.

A `spec` or `body` is its **keyword**, `fn`, `proof fn` or `spec fn`, followed by the rest of it.
Its **named** form with the name `N` is its keyword, a space, `N`, and the rest. For example,
`fn(n: u64) -> u64` named `bafyreiab…` is `fn bafyreiab…(n: u64) -> u64`.

The module has one **declaration** for each of the following, where `<name>` is a name
(Section 3.5):

1. for each definition involved, the named form of its `body`, with the name `<name>` of
   its link;
2. for `C`, the named form of the `spec` of `G`, with the name `<name>` of `C`'s link, a
   line feed, and `C`'s term;
3. for each cited goal to which the filling assigns a construction, the named form of the goal's
   `spec`, with the name `<name>` of the goal's link, a line feed, and the term of
   that construction; and
4. for each cited goal that the filling leaves open, `#[verifier::external_body]`, a line feed,
   the named form of the goal's `spec` with the name `<name>` of its link, a line
   feed, and `{ unimplemented!() }`.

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
- a goal or a definition involved has a `language` other than that of `G`;
- a reference names an object of the wrong kind; or
- no order exists, because the needs form a cycle.

Note: `#[verifier::external_body]` makes Verus assume a function's contract without verifying its
body. Section 3.1 excludes it from every object, so it appears only here, where composition
declares an assumption for each open cited goal, named by its goal.

Note: The module is a library crate with no standard library: it links only `core`, `alloc` and
`vstd`. Verus refuses a call to a function that has no Verus specification, such as one that reads
a file, so a program can perform no effect. Effects are the subject of `execution/v1`.

Note: A program and the lemmas about it compose naturally. A lemma's goal can state a property
of a definition, and a program's term can call the lemma, or any cited goal, which Verus verifies
against the callee's contract and never its body.

A definition `D` has a module of its own, formed in the same way with `D` in place of `C`: its
inputs are `D` and the definitions it links to, recursively. Its declarations are those of item 1, for
`D` and for each definition it cites. Composition fails for it as it does for a construction.

## 5. Acceptance

A well-formed construction `C`, with a filling, meets the conditions for a goal `G`, under the
release `<release>` of Verus, if and only if, for the module `M` that composition forms:

1. that release of Verus, verifying `M` as a library crate (`--crate-type=lib`) with every option
   at its default value, reports no error; and
2. the parser of that release reads the `verus!` block of `M` as exactly its declarations, one
   function item each, with each named `spec` the signature and contract of its item and each term
   its body, and each named `body` of a definition one item.

`C` is **accepted** against `G` if the conditions hold with the empty filling: every goal it
cites is an assumption. This is satisfaction relative to its holes ([CORE], Section 7), and is
what a checker decides. `C` **satisfies** `G` if the conditions hold with a closed filling, each
of whose constructions is accepted against the goal it is assigned to.

A well-formed definition `D` is **verified** if and only if the same conditions hold for its own
module (Section 4). A construction whose module includes a definition that is not verified is not
accepted, since Verus reports the definition's errors in that module too. A node MAY therefore
refuse to store or serve a definition that is not verified.

Note: Verus checks the termination of every function by default: a recursive function, or a
loop, needs a `decreases` clause, and the attribute that turns this off is excluded (Section 3.1).
An accepted program therefore terminates on every input that meets its `requires` clause.

Note: A function's name is the name of its own link, so no function can call itself:
in this version a program repeats with a loop, and a definition with a quantifier or a function of
`vstd`, such as `Seq::fold_left`. A later version can give a function a fixed name by which its own
text calls it, which composition replaces with its name.

Note: Condition 2 means that a construction is one function, and cannot close its body early to
add an item to the module, such as an `impl` or a second function with weaker checks.

Note: A goal that asks for the value of a program at an input (Section 3.2) is checked by Verus,
with the SMT solver, or with Verus's own interpreter through `assert(...) by (compute)`.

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
