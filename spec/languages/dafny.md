# Cronch Federation Protocol: Dafny (`dafny`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `dafny`, the language definition ([CORE], Section 7) under which goals are
the contracts of Dafny methods and lemmas, verified with Dafny [DAFNY]. A goal is a method's or a
lemma's signature and contract, with no body: a method's is the specification of a program, and a
lemma's the statement of a theorem. A construction is the body. The functions and predicates that
contracts mention are core definitions. Names derived from content hashes let a node without Dafny
read the references of each object from its bytes. Composition declares every method, lemma and
definition involved in one Dafny file, and acceptance is Dafny's: the file verifies, and Dafny's
audit finds no assumption in it. A program so accepted compiles to C#, Java, Go, JavaScript or
Python.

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

Dafny text
: A string of bytes that meets the requirements of Section 3.1.

Program
: A construction for a goal whose `spec` begins with `method(`: the body of a method.

Lemma
: A construction for a goal whose `spec` begins with `lemma(`: the body of a lemma.

Name
: The Dafny identifier by which an object refers to a hole, a cited construction or a definition
  (Section 3.5).

Word
: A maximal run of bytes of Dafny text that are ASCII letters, ASCII digits or `_`.

Blank
: The byte U+0009 (tab), U+000A (line feed) or U+0020 (space).

Module
: The Dafny source that composition produces, and that acceptance checks (Section 4).

Well-formed
: Of a goal, construction or definition: meeting every requirement of Section 3. Only
  well-formed objects are composed or checked.

## 2. Identifier

The `spec_lang` of a goal or definition in this language is `dafny@` followed by the version of a
release of Dafny [DAFNY], for example `"dafny@4.11.0"`. A release of Dafny fixes its verifier,
Boogie, and the version of the SMT solver Z3 that it ships and uses by default, so the identifier
fixes the whole checker. Goals that differ only in the release have different content hashes, and
a construction for one does not satisfy the other.

Note: Dafny 4.11.0 ships Z3 4.12.1 as its default solver ([DAFNY-Z3]).

## 3. Encoding

### 3.1. Dafny Text

A specification, a term and the body of a definition are Dafny text: a string of bytes that

1. is valid UTF-8 [RFC3629];
2. is not empty;
3. contains no control character other than U+0009 (tab) and U+000A (line feed);
4. neither begins nor ends with a blank;
5. does not contain the byte `@`;
6. does not contain the bytes `//` or `/*`;
7. contains no byte `{` whose next byte other than a blank is `:`;
8. contains none of the following words: `assume`, `expect`, `import`, `include`, `module` and
   `print`; and
9. contains no word `decreases` whose next byte other than a blank is `*`.

| Text | Rule | Why it is excluded |
| --- | --- | --- |
| `{:axiom}`, `{ :verify false}`, `{:extern}`, `{:options "..."}` | 7 | Attributes: an axiom, a declaration not verified, code outside Dafny, or options that turn checks off ([DAFNY-AUDIT]). |
| `@Axiom` | 5 | The same attributes in their newer syntax ([DAFNY-AT]). |
| `assume P;` | 8 | An unproved assumption. |
| `expect P;` | 8 | Checked only at run time, where it halts: a program that uses it need not return. |
| `decreases *` | 9 | A method that may not terminate. |
| `include "x.dfy"`, `import M`, `module M { }` | 8 | Code from the checking node's files, or a second module. |
| `print x;` | 8 | An effect. |
| `// ...`, `/* ... */` | 6 | Comments, so that rule 7 needs to look only at the next bytes. |

Note: Rules 5 to 9 play the part of `lean4`'s rule on axioms, and are checked on the bytes, with no
toolchain. A word inside a string literal counts too, as a reference does (Section 3.6). Two
assumptions in Dafny have no such rule, since bytes cannot show them: a loop and a `forall`
statement with no body. Acceptance excludes them with Dafny itself (Section 5).

### 3.2. Goals

A goal's `spec` is the Dafny text of a method's or a lemma's signature and contract, with no name
and no body. It begins with `method(` for a program, or with `lemma(` for a lemma, followed by the
parameters, the `returns` clause if there is one, and the `requires`, `ensures` and `decreases`
clauses, if any:

```dafny
method(s: seq<int>) returns (m: int)
  requires |s| > 0
  ensures sha256_<digest>(s, m)
```

A `spec` MUST NOT contain the word `modifies`. A `spec` may cite definitions, by the names of
Section 3.5, and MUST NOT refer to a hole. The digests of its citations (Section 3.6) MUST be
exactly those of the hashes in the goal's `context`, and each MUST be the content hash of a
definition: a `spec` cannot cite a construction, since a contract can only call functions.

Note: Without `modifies`, a method changes nothing that existed before it was called. It may still
allocate arrays and change them, so a program is a function of its parameters.

Note: This version allows no type parameters: the keyword is followed directly by `(`. A later
version can allow them, `method<T>(`, without changing the meaning or content hash of any goal
valid under this one, since names are inserted after the keyword (Section 4). Datatypes, classes
and traits would be further kinds of definition, distinguished by their keyword.

Note: A goal asks for the value of a program at an input through a definition that specifies the
program, for example `method() returns (y: nat) ensures y == sha256_<digest>(21)`, where the
definition is `function(n: nat): nat { n * 2 }`.

### 3.3. Definitions

A definition's `body` is the Dafny text of a function or a predicate, with no name: it begins with
`function(`, `predicate(`, `ghost function(` or `ghost predicate(`, followed by its parameters,
its result type if it is a function, its clauses if any, and its body:

```dafny
ghost predicate(s: seq<int>, m: int) {
  m in s && forall i :: 0 <= i < |s| ==> s[i] <= m
}
```

A `body` may cite other definitions, and MUST NOT refer to a hole. The digests of its citations
MUST be exactly those of the hashes in the definition's `context`, and each MUST be the content
hash of a definition.

Note: A `function` or `predicate` that is not `ghost` compiles, so a program can call it.

### 3.4. Constructions

A construction's `term` is the Dafny text of the body of the method or lemma that its goal
specifies: a block, which begins with `{` and ends with `}`.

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

Note: These are the names of `lean4` and `verus`, and are valid Dafny identifiers.

### 3.6. References

The references of a `spec`, a `body` or a term are found in its bytes, as in `verus`: each
occurrence of the bytes `sha256_` in it is a reference,

- to a hole if the five bytes before it are `hole_`, and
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

A `spec` or `body` is its **keyword**, `method`, `lemma`, `function`, `predicate`,
`ghost function` or `ghost predicate`, followed by the rest of it. Its **named** form with the
name `N` is its keyword, a space, `N`, and the rest. For example, `function(n: nat): nat` named
`sha256_ab…` is `function sha256_ab…(n: nat): nat`.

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

The module is each declaration followed by two line feeds, in order. For the goal and the
construction of Section 3.2 and the definition of Section 3.3, with `<D>` the digest of the
definition and `<C>` that of the construction:

```dafny
ghost predicate sha256_<D>(s: seq<int>, m: int) {
  m in s && forall i :: 0 <= i < |s| ==> s[i] <= m
}

method sha256_<C>(s: seq<int>) returns (m: int)
  requires |s| > 0
  ensures sha256_<D>(s, m)
{
  m := s[0];
  var i := 1;
  while i < |s|
    invariant 1 <= i <= |s|
    invariant m in s
    invariant forall j :: 0 <= j < i ==> s[j] <= m
  {
    if s[i] > m {
      m := s[i];
    }
    i := i + 1;
  }
}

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
has, in place of the declaration of item 3, the named form of the goal's `spec` with the name
`{:axiom} hole_sha256_<digest>` of its content hash, and no body. It needs the names of the
citations of its `spec`. Where the filling leaves no hole open, it forms exactly the module that
composition forms.

Note: A method or lemma with no body and the attribute `{:axiom}` is one whose contract Dafny
assumes. Section 3.1 excludes attributes from every object, so `{:axiom}` appears only here, where
composition declares an assumption for each open hole, named by its goal.

Note: The module has no `Main` method and no `include` or `import`: it uses only Dafny's built-in
types. A program can perform no effect: `print` is excluded, and Dafny refuses a call to anything
the module does not declare. Effects are the subject of `execution/v1`.

A definition `D` has a module of its own, formed in the same way with `D` in place of `C`: its
inputs are `D` and the definitions it cites, which are those in the `context` of `D`, and those
in the `context` of a cited definition, recursively. Its declarations are those of item 1, for
`D` and for each definition it cites. Composition fails for it as it does for a construction.

## 5. Acceptance

A well-formed complete construction `C` satisfies its goal `G`, whose `spec_lang` is
`dafny@<release>`, if and only if, for the module `M` that composition forms for `C`, with the
release `<release>` of Dafny and every option at its default value:

1. `dafny verify` of `M` exits with status 0;
2. `dafny audit` of `M` exits with status 0 and reports no finding ([DAFNY-AUDIT]); and
3. the parser of that release reads `M` as exactly its declarations, one method, lemma, function
   or predicate each, with each named `spec` the signature and contract of its declaration and each
   term its body, and each named `body` of a definition one declaration.

A partial construction, together with a filling, satisfies its goal if and only if the same
conditions hold for the module that composition forms with that filling.

A partial construction, together with a filling that leaves some or all of its holes open,
satisfies its goal **relative to its holes** ([CORE], Section 7) if and only if the same conditions
hold for the module that composition with open holes forms with that filling, except that the
audit may report, for the declaration of each open hole, that it has the attribute `{:axiom}`.

A well-formed definition `D` is **verified** if and only if the same conditions hold for its own
module (Section 4). A construction whose module includes a definition that is not verified does
not satisfy its goal, since Dafny reports the definition's errors in that module too. A node MAY
therefore refuse to store or serve a definition that is not verified.

| Module | `verify` (Dafny 4.11.0) | `audit` (Dafny 4.11.0) | Satisfies its goal |
| --- | --- | --- | --- |
| The module of Section 4 | passes | no finding | yes |
| A term `{ r := x; }` for `ensures r == x + 1` | error: "a postcondition could not be proved" | no finding | no |
| A loop with no body: `while r < n invariant r <= n` | warning: "this loop has no body" | "Definition contains loop with no body" | no |
| A `forall` statement with no body, for `ensures false` | warning: "this forall statement has no body" | "Definition contains `forall` statement with no body" | no |
| A definition `function(n: nat): nat ensures false`, with no body | warning: "part of a bodyless function" | "Compiled declaration has no body and has an ensures clause" | no |
| An open hole, `method {:axiom} hole_sha256_<digest>(...)` | passes | `{:axiom}` on the open hole | relative to its holes |

Note: Condition 1 fails on a warning, since Dafny exits with a failure status when it warns unless
`--allow-warnings` is given ("Compilation failed because warnings were found and --allow-warnings
is false"). Dafny 4.11.0 warns for each assumption in the table, so conditions 1 and 2 each reject
it: condition 2 does not depend on which warnings a release gives.

Note: Dafny checks the termination of every method and function by default, and `decreases *`, the
only way to turn this off, is excluded (Section 3.1). An accepted program therefore terminates on
every input that meets its `requires` clause.

Note: A method's name is the digest of its own content hash, so no method can call itself: in this
version a program repeats with a loop, and a definition with a quantifier or a sequence
comprehension. A later version can give a declaration a fixed name by which its own text calls it,
which composition replaces with its name.

Note: Condition 3 means that a construction is one body, and cannot close its body early to add a
declaration to the module. No added declaration could make a false goal hold, since conditions 1
and 2 check every declaration in `M` and Dafny rejects a second declaration of a name, but a
construction is one body all the same.

Note: Dafny has no notations or overloading, and the module has one namespace, whose names are the
digests of content hashes. A declaration therefore cannot change the meaning of another's `spec`,
and a goal means the same in every module that includes it.

A node MAY bound the time, memory and size of verification, and MAY reject a construction that
exceeds its bounds, even though the construction satisfies its goal. A node MUST NOT accept a
construction that does not satisfy its goal.

## 6. Security Considerations

**Trusted base.** As with `verus`, and unlike `lean4`, an accepted construction is trusted on the
verdict of Dafny, Boogie and Z3, and on the audit. No proof certificate is produced for a second
checker to confirm. A node should record which checker accepted each construction ([CORE],
Section 11), and a node that requires an independent check should not accept goals in this
language.

**The audit.** Dafny's documentation says that `dafny audit` is under development. A finding that
a later release adds can only reject more modules, since a construction is accepted only when there
is none. A release whose audit and verifier both missed an assumption would accept a construction
that relies on it: the bytes rules of Section 3.1 exclude every assumption that bytes can show for
that reason, so that only loops and `forall` statements with no body depend on Dafny, which both
warns and reports a finding for each in 4.11.0.

**Determinism.** Z3 is deterministic for a given version, input and resource limit, which the
release fixes. A construction that verifies close to the resource limit may be accepted by one
node and rejected by another, if the nodes run on different platforms. Producers should leave
margin.

**Running a program.** Running an accepted program compiles it with the compiler of the release,
which is then trusted to preserve the verified behavior. A program that chooses a value with `:|`
may choose differently on different targets; a goal that needs one answer says so in its
`ensures` clause.

**References in strings.** A term that mentions a name or an excluded word in a string literal is
not well-formed (Sections 3.1 and 3.6). Producers should write names only where they are used.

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

[DAFNY]
: The Dafny releases, <https://github.com/dafny-lang/dafny/releases>.

[DAFNY-AUDIT]
: "Dafny Reference Manual", Section 13.6.1.8, `dafny audit`,
  <https://dafny.org/dafny/DafnyRef/DafnyRef#sec-dafny-audit>.

### 7.2. Informative References

[DAFNY-AT]
: "Dafny Reference Manual", Section 11.9, New attribute syntax,
  <https://dafny.org/dafny/DafnyRef/DafnyRef#sec-at-attributes>.

[DAFNY-Z3]
: `DefaultZ3Version` in Dafny 4.11.0,
  <https://github.com/dafny-lang/dafny/blob/v4.11.0/Source/DafnyCore/DafnyOptions.cs#L459>.
