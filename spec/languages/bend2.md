# Cronch Federation Protocol: Bend 2 (`bend2`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `bend2`, the language family ([CORE], Section 4.1) under which goals are
the laws of Bend 2 [BEND], checked with Bend. A goal is a law with no name: the statement of a
theorem about Bend functions. A construction is the def that proves it. The functions that laws
mention are core definitions. Each object carries its links beside its text, under names derived
from them, as in `dafny`. Composition writes every law, def and definition involved in one Bend
file, and acceptance is Bend's: the file's proofs check, with no open law, no foreign code, and
no `@unsafe` def other than those that stand for the open cited goals, and, once no cited goal is
open, Bend's kernel checks them again.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the family's forms and its languages (Sections 2 and 3), and what its
checkers decide ([CORE], Section 7): composition (Section 4) and acceptance (Section 5). It
defines no identity function for `reuse/v1`, so a goal's identity hash is its content hash
([REUSE], Section 2.2).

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

Bend text
: A string of bytes that meets the requirements of Section 3.1.

Head
: The first line of a term or of a definition's body: the bytes before its first line feed.

Body
: The bytes of a term or of a definition's body after its first line feed.

Name
: The Bend identifier by which an object refers to a cited goal or a definition (Section 3.5).

Word
: A maximal run of bytes of Bend text that are ASCII letters, ASCII digits or `_`.

Indented
: Of a text: the text with two spaces (U+0020) before each of its lines that is not empty.

Module
: The Bend source that composition produces, and that acceptance checks (Section 4).

Well-formed
: Of a goal, construction or definition: meeting every requirement of Section 3. Only
  well-formed objects are composed or checked.

## 2. Language

This document defines the language family `bend2`: a language family object ([CORE],
Section 4.1) whose `name` is `"bend2"` and whose `forms` are the bytes of
`spec/languages/bend2.cddl`. A language of the family names the Base library that its goals and
definitions use without a link:

```cddl
bend2-prelude = {
  "type": "bend2/prelude",
  "base": tstr,
}
```

`base`
: The SHA-256 [FIPS180-4] of the bytes of a release's `bend2/base.bend`, in lowercase
  hexadecimal: 64 characters.

A release whose `base.bend` has the same bytes as another's makes the same language. A release
that changes it makes a new language, whose goals may mean something else.

`vectors/bend2.json` gives the content hash of the family and of the language of Bend 2.0.41,
whose `base` is `bf00428ba6320fc92de5db11d2c2efd59ebbea8716b0ff8406b19e6f0a97676a`.

A release of Bend [BEND] whose `base.bend` has the language's `base` is a checker of that
language ([CORE], Section 7). A release is named wherever acceptance (Section 5) runs it, never
in an object. Two releases may disagree on a construction, since Bend's checker is a program with
no specification apart from it. Each reader chooses which releases it trusts, and a disagreement
shows as two check receipts with different results.

Note: Bend's prelude is `import Base`, which every module begins with (Section 4).

## 3. Encoding

### 3.1. Bend Text

A specification, a term and the body of a definition are each a form ([CORE], Section 7.1):

```cddl
bend2-source = {
  "type": "bend2/source",
  "text": tstr,
  "links": [* reference],
}

reference = ["goal", link] / ["def", link]
```

`text`
: Bend text, below.

`links`
: The references that the text makes (Section 3.6), in strictly ascending order of their
  encodings, and therefore without repetition. `["goal", g]` cites the goal `g`, and
  `["def", d]` the definition `d`.

Bend text is a string of bytes that

1. is valid UTF-8 [RFC3629];
2. is not empty;
3. contains no control character other than U+000A (line feed);
4. neither begins nor ends with a space or a line feed;
5. does not contain the byte `#`;
6. does not contain the byte `?`; and
7. contains neither of the words `import` and `unsafe`.

| Text | Rule | Why it is excluded |
| --- | --- | --- |
| a tab, CR LF | 3 | Bend's indentation is spaces, and composition indents by spaces (Section 4). |
| `# ...` | 5 | A comment, so that a name or a word in it would not count (Section 3.6). |
| `?TODO`, `?goal` | 6 | A hole left open. |
| `def f?(..)` | 6 | The same as `@unsafe def f(..)`. |
| `import "./e.c"` | 7 | A foreign function, whose code Bend cannot check, or a module from the checking node's files. |
| `@unsafe` | 7 | A def whose termination is not checked. Composition writes the only `@unsafe` defs of a module, one for each open cited goal. |

Note: Bend's checker rejects a proof that relies on `@unsafe` or foreign code, and an open law or
a `?TODO`, so rules 6 and 7 do not stand in for it. They keep a module's every `@unsafe` def the
work of composition, so that acceptance can name them (Section 5), and keep a definition from
reading the checking node's files.

### 3.2. Goals

A goal's `spec` is the Bend text of a law with no name: the lines that follow `law <name>:` in
Bend, with their indentation removed. Each line but the last is a parameter, `for x: T`, or a
witness, `exs y: T`, and the last is the claim:

```bend
for +x: Nat
{Nat.add(x, 0n) == x : Nat}
```

A `spec` may cite definitions, by the names of Section 3.5, and MUST NOT cite a goal. A `spec`
MUST NOT contain the word `self`.

Note: The `+` marks a parameter that the proof may use more than once. Bend's values are used at
most once by default.

### 3.3. Definitions

A definition's `body` is the Bend text of a def with no name: its head is the parameter list and
the result type, which begins with `(`, and its body, which is not empty, the def's body, with its
indentation removed:

```bend
(n: Nat) -> Nat
match n:
  case 0n:
    0n
  case 1n+p:
    2n+self(p)
```

A `body` may cite other definitions, and MUST NOT cite a goal. The word `self` in it names the
definition itself (Section 4), so that a definition can recurse.

Note: This version has no definitions of datatypes (`type`). A later version can add them as a
further kind of definition, distinguished by the first word of the text, without changing the
meaning or content hash of any definition valid under this one.

### 3.4. Constructions

A construction's `term` is the Bend text of the def that proves the law its goal states, with no
name: its head is the def's parameter list, which begins with `(` and ends with `)`, and its body,
which is not empty, the def's body, with its indentation removed:

```bend
(x)
match x:
  case 0n:
    {==}
  case 1n+p:
    %self(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
    {==}
```

A term may cite definitions, and goals in the same language. It uses a law by citing its goal,
and the word `self` in it names its own law, the induction hypothesis. The goals it cites are its
holes ([CORE], Section 4.3).

### 3.5. Names

The name of an object is the text representation of its content hash ([CORE], Section 3.2): 59
characters that begin with `bafyrei`. A text writes each reference as the name of the object it
names: `["def", d]` as the name of `d`, and `["goal", g]` as the name of `g`.

Note: These are the names of `dafny`, `lean4` and `verus`, and are valid Bend identifiers.

### 3.6. References

The names of a text are found in its bytes, as in `dafny`: each occurrence of the bytes `bafyrei`
in it begins a name.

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

The **def** of a text `T` with the name `N` is `def `, `N`, the head of `T`, `:`, a line feed, and
the body of `T` indented, where each word `self` of `T` is first replaced by `N`. The **law** of a
`spec` with the name `N` is `law `, `N`, `:`, a line feed, and the `spec` indented.

The module has one **declaration** for each of the following, where `<name>` is a name
(Section 3.5), and each law and def is followed by two line feeds:

1. for each definition involved, the def of its `body`, with the name of its link;
2. for `C`, the law of the `spec` of `G` and the def of `C`'s term, each with the name of `C`'s
   link;
3. for each cited goal to which the filling assigns a construction, the law of the goal's `spec`
   and the def of that construction's term, each with the name of the goal's link; and
4. for each cited goal that the filling leaves open, the law of the goal's `spec` with the name
   `<name>` of the goal's link, then `@unsafe def <name>():`, a line feed, and `  <name>()`: a def
   that calls itself, which Bend takes as a proof of the law without checking it.

A declaration **declares** its name, and **needs** the names of the references of its `spec` or
`body` and of its term (Section 3.6). The declarations are placed in the following order: of the
declarations not yet placed whose needs have all been placed, the next is the one whose name is
least in bytewise order. Since every other declaration is needed by `C`'s, directly or not, `C`'s
is last.

The module is `import Base`, two line feeds, and each declaration, in order. For the goal of
Section 3.2 cited by a construction `(x)` / `<H>(<D>(x))`, with `<H>` the name of that goal, for a
goal that states `{Nat.add(<D>(x), 0n) == <D>(x) : Nat}` for every `+x: Nat`, with `<D>` the name
of the definition of Section 3.3, `<C>` that of the construction, and an empty filling:

```bend
import Base

law <H>:
  for +x: Nat
  {Nat.add(x, 0n) == x : Nat}

@unsafe def <H>():
  <H>()

def <D>(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      2n+<D>(p)

law <C>:
  for +x: Nat
  {Nat.add(<D>(x), 0n) == <D>(x) : Nat}

def <C>(x):
  <H>(<D>(x))

```

With the filling that assigns `<H>` the construction of Section 3.4, the declaration of `<H>` is
instead its law and the def of that construction, in which `self` is `<H>`.

Composition fails if:

- an object involved is not well-formed;
- a goal or a definition involved has a `language` other than that of `G`;
- a reference names an object of the wrong kind; or
- no order exists, because the needs form a cycle.

Note: Bend checks the defs of a file in order, and a def sees only the defs above it, so a law
and the defs it needs must come before the def that uses it. The order above places each
declaration after its needs. A construction that names itself by its own name instead of `self`
cannot exist, since a name is a content hash.

Note: Every line of a spec, term or body is indented by composition, so no object can add a
declaration at the top level of the module: the module's top-level lines are exactly those that
composition writes.

A definition `D` has a module of its own, formed in the same way with `D` in place of `C`: its
inputs are `D` and the definitions it links to, recursively. Its declarations are those of item 1,
for `D` and for each definition it cites. Composition fails for it as it does for a construction.

## 5. Acceptance

Acceptance runs the release `<release>` of Bend whose `base.bend` has the SHA-256 of the
language's `base`, installed from its release archive, in an empty directory that holds only the
module, as `M.bend`, with every option at its default value and the environment variable
`BEND_NO_TELEMETRY` set to `1`.

A well-formed construction `C`, with a filling, meets the conditions for a goal `G` under
`<release>` if and only if, for the module `M` that composition forms and the number `k` of cited
goals that the filling leaves open:

1. if `k` is 0, `bend M.bend --verdict` exits with status 0, writes exactly `ALL PROOFS CHECK`
   and a line feed to standard output, and nothing to standard error; and
2. if `k` is more than 0, `bend M.bend --check-only` exits with status 1, writes nothing to
   standard output, and writes exactly the following to standard error, each line followed by a
   line feed:

   ```text
   SOME PROOFS FAIL
   Error: <n defs rely> on unsafe or foreign code:
   defs that depend on @unsafe: <names>
   ```

   where `<names>` are, separated by `, ` and in the order in which the module declares them, the
   names of the open cited goals and of every declaration that needs one of them, directly or
   not, `n` is how many there are, and `<n defs rely>` is `1 def relies` if `n` is 1, and
   otherwise `n` in decimal followed by ` defs rely`.

`C` is **accepted** against `G` if the conditions hold with the empty filling: every goal it
cites is an assumption. This is satisfaction relative to its holes ([CORE], Section 7), and is
what a checker decides. `C` **satisfies** `G` if the conditions hold with a closed filling, each
of whose constructions is accepted against the goal it is assigned to.

A well-formed definition `D` is **verified** if and only if condition 1 holds for its own module
(Section 4). A construction whose module includes a definition that is not verified is not
accepted, since Bend reports the definition's errors in that module too. A node MAY therefore
refuse to store or serve a definition that is not verified.

| Module (Bend 2.0.41) | Output | Accepted |
| --- | --- | --- |
| The module of Section 4, with `<H>` filled by the construction of Section 3.4 | `ALL PROOFS CHECK` | yes |
| The module of Section 4, `<H>` open | `defs that depend on @unsafe: <H>, <C>` | yes, relative to `<H>` |
| The same, with `<H>` filled by `(y)` / `{==}` | expected `{Nat.add(y, 0n) == y : Nat}` | no |
| A term `(x)` / `{==}` for `{Nat.add(x, 1n) == x : Nat}` | expected `Nat.add(x, 1n)`, observed `x` | no |
| A term `()` / `self()` for `{0n == 1n : Nat}` | the recursion does not decrease | no |
| A definition `(n: Nat) -> Nat` / `self(n)` | the recursion does not decrease | not verified |

Note: Condition 2 asks Bend's everyday checker, `bend.ts`, which checks every def but the `@unsafe`
ones, reports a type error in preference to them, and lists them only when nothing else fails.
The list names, besides the open cited goals, exactly the declarations whose proofs rest on them,
so a module that leaned on any other `@unsafe` def would name it too. Condition 1 asks Bend's kernel too, which `--verdict` runs after the everyday
checker passes. So a construction is accepted relative to its holes on the everyday checker's
word, and satisfies its goal only once the kernel has checked the whole closed module.

Note: A cited goal is declared open as a law whose def is `@unsafe`, and not as a parameter of the
law that cites it, because Bend uses a function parameter at most once: a proof that uses its
hole twice would be rejected. An `@unsafe` def with no parameters for a law with some, whose body
calls itself, is one Bend 2.0.41 takes for a proof of any law. It is preferred to `?TODO`, which
Bend reports only as a count of holes, with no names.

Note: `--verdict` needs Lean 4.34.0 exactly on the `PATH`, or `$BENDTT` set to a built kernel, and
builds the kernel once, in `~/.bend/bendtt`.

A node MAY bound the time, memory and size of checking, and MAY reject a construction that
exceeds its bounds, even though the construction satisfies its goal. A node MUST NOT accept a
construction that does not satisfy its goal.

## 6. Security Considerations

**Trusted base.** Bend's everyday checker has no proof, and its theory has `Type : Type` and no
positivity check: it stays consistent only by never using as evidence code that is not checked to
terminate ([BEND-GUIDE], "Under the Hood"). Its kernel, `bendtt.lean`, has Lean proofs that no def
it accepts has the type `Empty` and that live code halts, but the translation from Bend into the
kernel has none. Condition 1 runs both, so satisfaction rests on the kernel and the translation;
acceptance relative to holes on the everyday checker alone. A node should record which checker
accepted each construction ([CORE], Section 11), and should trust a check receipt of a partial
construction only as a step towards one of the closed module.

**The kernel's fuel.** The kernel does not yet share comparisons of one value, and can run out of
fuel on a proof that the everyday checker accepts. Such a construction is not accepted under
condition 1. Fuel is fixed by the release, so every node with that release decides alike.

**Determinism.** Bend uses no SMT solver: a release decides a module the same way on every run,
and the vectors' modules gave byte-identical output on repeated runs under 2.0.41.

**The checker's environment.** Run from its source checkout under Bun, Bend reads the
`bunfig.toml` and `.env` of the directory it runs in, through which a project can make it print a
verdict it did not reach ([BEND-INSTALL]). Acceptance runs the installed release, in an empty
directory, for that reason.

**Network.** Bend asks bend-lang.com once a day whether a newer release exists, unless
`BEND_NO_TELEMETRY` is `1`. Acceptance sets it. A module imports only `Base`, so checking it
fetches no package.

**Running a program.** A definition compiles to C, JavaScript or a GPU kernel with Bend's
compiler, which is not verified. A program proved correct may be miscompiled.

**References in strings.** A text that mentions a name or an excluded word in a string literal is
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

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[BEND]
: The Bend releases, <https://github.com/bendlang/bend/releases>.

### 7.2. Informative References

[BEND-GUIDE]
: "Bend", the guide that each release prints with `bend guide`, `guide/GUIDE.md` in the release,
  <https://github.com/bendlang/bend/blob/v2.0.41/guide/GUIDE.md>.

[BEND-INSTALL]
: "Can you install Bend2 from source?", <https://bend2.dev/notes/install-bend2-from-source/>.
