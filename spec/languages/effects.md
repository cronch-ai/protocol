# Cronch Federation Protocol: Effects (`effects`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `effects`, the language definition ([CORE], Section 7) in which effectful
programs are stated. Its definitions are **effect signatures**, which declare operations and the
shapes of their arguments and responses in CDDL [RFC8610]. Its goals are **effects goals**, which
name the operations that a program may request, and a property that every run of it satisfies,
written in a **host** language such as `lean4` [LEAN4]. Its constructions are terms of the host:
state machines that emit requests and are resumed with responses, checked by the host's checker. How
a program is run is the subject of `effects/v1` [EFFECTS-V1].

## Status of This Document

This document is a draft for discussion, and is subject to change. It has no test vectors yet,
and binds no host. Implementations based on it should expect incompatible revisions before version
1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the three things that [CORE], Section 7, requires of a language
definition, for effectful programs: the encoding of signatures and goals (Sections 3 and 4),
composition and acceptance (Section 6), together with the semantics of a program as a machine
(Section 5) on which acceptance rests. Composition and acceptance are delegated to a host, under a
binding that the host's language definition specifies (Section 7).

The meaning of each operation, the running of programs, and the checks that a runner makes are
outside its scope. [EXECUTION] performs operations, and [EFFECTS-V1] runs programs.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Data
: A data item in the encoding profile of [CORE], Section 2: an unsigned integer, a byte string, a
  text string, an array of data, or a map from text strings to data.

Effect signature
: A definition in this language that declares operations (Section 3).

Operation
: A named action of an effect signature, with the CDDL rules that its arguments and its response
  match, and its safety (Section 3).

Host
: The language in which an effectful program, and the property it satisfies, are written
  (Section 7).

Effects goal
: A goal in this language: the operations a program may use, and the property its runs satisfy
  (Section 4).

Machine
: The semantics of a program: an initial step, and a step that resumes it with a response
  (Section 5).

Trace
: The sequence of events of a run of a machine: each request, each response, and the result
  (Section 5).

## 2. Identifier

The `spec_lang` of a goal or definition in this language is `effects@` followed by a version of
this language, a positive integer in decimal without leading zeros. This document defines version
1: `"effects@1"`. Its definitions are effect signatures, and its goals are effects goals. Its
constructions are terms of the host language, which the host checks.

## 3. Effect Signatures

```cddl
effects-signature = {
  "type": "effects/signature",
  "cddl": tstr,
  "operations": { + operation-name => operation },
}

operation-name = tstr .regexp "[a-z][a-z0-9_]*"

operation = {
  "args": rule-name,
  "response": rule-name,
  "safety": "safe" / "idempotent" / "unsafe",
  ? "units": [+ unit],
}

rule-name = tstr .regexp "[A-Za-z][A-Za-z0-9-]*"
```

The `body` of an effect signature is the typed form `effects/signature` ([CORE], Section 7.1),
and its `context` MUST be empty.

`cddl`
: CDDL rules [RFC8610], in the syntax of [RFC8610],
  [Appendix B](https://www.rfc-editor.org/rfc/rfc8610#appendix-B). They may refer to the rules of
  the prelude ([RFC8610], [Appendix D](https://www.rfc-editor.org/rfc/rfc8610#appendix-D)) and to
  the rules of `core.cddl`, `budget-v1.cddl` and `effects-v1.cddl`, and MUST NOT define a rule of
  the same name as one of those. It MAY be empty.

`operations`
: The signature's operations, by name.

`args`, `response`
: The names of the rules that the arguments, and the response, of the operation match. Each MUST
  be a rule that `cddl` defines, or one to which it may refer.

`safety`
: Whether performing the operation changes the state of the world, in the sense of HTTP methods
  ([RFC9110], [Section 9.2.1](https://www.rfc-editor.org/rfc/rfc9110#section-9.2.1)): `safe` if it
  does not; `idempotent` if performing it more than once with the same arguments has the effect of
  performing it once ([RFC9110],
  [Section 9.2.2](https://www.rfc-editor.org/rfc/rfc9110#section-9.2.2)); and `unsafe` otherwise.

`units`
: Optional. The units of `budget/v1` ([BUDGET], Section 3) that performing the operation may
  consume, in addition to `effects/v1:requests` ([EFFECTS-V1], Section 7).

An effect signature is well-formed, and its language's checker accepts it, if it matches the rule
`effects-signature`, its `cddl` is valid CDDL as the above requires, and every rule that it names
exists. Arguments and responses are data, and a rule that no data matches, such as one that
requires a floating-point number, is permitted but cannot be satisfied.

Note: An effect signature states only shapes. What an operation does is stated in prose, by
whoever defines the signature, and is trusted of the executor that performs it ([EXECUTION],
Section 7). A proof about a program holds for every response of the right shape (Section 5), so it
does not rest on that prose.

Note: Showing output to a person, and asking a person to approve a step, are operations like any
other. A signature for them is a separate document.

## 4. Effects Goals

```cddl
effects-goal = {
  "type": "effects/goal",
  "host": spec-lang,
  "uses": [* use],
  "ensures": bstr,
}

use = {
  "signature": hash,
  "operations": [+ operation-name],
}
```

The `spec` of an effects goal is the typed form `effects/goal`.

`host`
: The `spec_lang` of the host language (Section 7). It MUST NOT name a version of this language.

`uses`
: The operations that the program may request, grouped by the content hash of the effect
  signature that declares them. Each `signature` MUST be the content hash of a well-formed effect
  signature, and the uses MUST appear in strictly ascending bytewise order of it. Each use's
  `operations` MUST be operations that its signature declares, in strictly ascending order of their
  encodings. `uses` MAY be empty: the goal is then of a pure program, which halts without
  requesting anything.

`ensures`
: A specification in a form of the host language, which the host binding (Section 7) reads as a
  property of an input and a trace.

The goal's `context` MUST consist of exactly the signature of each use and the content hashes
that `ensures` cites, as the host language finds them.

This language defines no identity function ([CORE], Section 7). An effects goal's identity hash for
`reuse/v1` is its content hash.

Note: The uses are the capabilities of the program, named in its type, as a list that a node reads
without the host's toolchain. A runner compares them with a grant ([EFFECTS-V1], Section 8) before
it runs anything.

Note: With no uses, every program, pure or effectful, is stated and run the same way. A pure
`double` is `start(n) = halt(2 * n)`, under the property that every trace is a prefix of
`[halted(2 * n)]`, and any grant, the empty one included, covers its goal.

## 5. Machines

A machine is a pair of functions over a state, whose type the program chooses:

- `start(input)`, which returns a state and an action; and
- `resume(state, response)`, which returns a state and an action.

An **action** is either a request, of an operation, named by the index of a use and its name, with
arguments that are data; or a halt, with a result that is data. The input, each response and the
result are data.

A **trace** of a machine for an input is a sequence of events, each:

- `requested(use, operation, args)`;
- `answered(response)`; or
- `halted(result)`.

The **event** of an action is `requested(use, operation, args)` for a request, and `halted(result)`
for a halt. The traces of a machine for an input are the smallest set that contains the empty
sequence and:

- the sequence of one event, that of the action of `start(input)`; and
- for each trace `t` that ends in a request, whose state after its last action is `s`, and for every
  datum `r`: `t` followed by `answered(r)`, and `t` followed by `answered(r)` and the event of the
  action of `resume(s, r)`.

A run follows one trace, from its start, and is stopped or halts at one of its events.

Note: The response in a trace is any datum, not only one that matches the operation's response rule,
so a host need not reason about CDDL. A runner never resumes a machine with a response that does not
match ([EFFECTS-V1], Section 8), so a program loses nothing by handling only the responses it
expects and halting otherwise.

Note: A machine's state is data of the host, not a closure. A runner may therefore suspend a run,
move it, or keep it across a restart; and replaying a transcript ([EFFECTS-V1], Section 6.2) needs
only the program, the input and the responses.

## 6. Constructions, Composition and Acceptance

The `term` of a construction of an effects goal is in a form of the host language, and its holes
are goals of the host language. Composition is the host's composition.

A complete construction `C` satisfies an effects goal `G` if and only if the construction with the
same `term`, `holes` and `deps` satisfies the host goal that the host binding derives from `G`.
That goal states that the term is a machine (Section 5) for which every trace, for every input,
satisfies:

1. **Uses.** Each request in the trace names a use of `G`, by its index in `uses`, and one of that
   use's `operations`; and
2. **Ensures.** The property that `ensures` states holds of the input and the trace.

A partial construction, with a filling, satisfies `G` if and only if the composed construction
does.

Note: The set of traces is closed under prefixes (Section 5), so condition 2 is a safety property:
it holds of every run, however early a runner stops it ([EFFECTS-V1], Section 8). A property that a
run eventually halts is not one that a trace can show, and this document does not state one.

## 7. Host Bindings

A language is a **host** of `effects` if its language definition specifies a binding, which
states:

1. the host types that represent data, events and machines, as Section 5 describes them;
2. the host goal that it derives from an effects goal, and so the obligation of Section 6;
3. how a node evaluates the initial step and the resuming step of a machine, which MUST be
   deterministic: the same machine, input and responses always produce the same requests and
   result; and
4. how data is converted to and from its host representation, which MUST be a bijection between
   data and the host values that represent it.

Note: This document binds no host. Appendix A sketches a binding for `lean4`, which belongs in
`lean4.md`.

## 8. Security Considerations

**Shapes, not truth.** An effect signature states the shapes of responses, not what an operation
does. A proof about a program holds for every response, so an executor that responds falsely
cannot make a program violate its goal. It can make the program act on false information.

**Arguments carry data.** The uses of a goal bound which operations a program requests, not what it
sends in their arguments. A goal that must not disclose some input states so in `ensures`.

**Trust in the host.** A program is checked by the host's checker, and run by the host's
evaluation, which a binding places in the trusted base of every run.

## 9. References

### 9.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[BUDGET]
: "Cronch Federation Protocol: Budgets", version 1, `spec/budget-v1.md`.

[EFFECTS-V1]
: "Cronch Federation Protocol: Effectful Programs", version 1, `spec/effects-v1.md`.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

[RFC9110]
: Fielding, R., Ed., Nottingham, M., Ed., and J. Reschke, Ed., "HTTP Semantics", STD 97, RFC 9110,
  June 2022, <https://www.rfc-editor.org/info/rfc9110>.

### 9.2. Informative References

[EXECUTION]
: "Cronch Federation Protocol: Execution of Effects", version 1, `spec/execution-v1.md`.

[LEAN4]
: "Cronch Federation Protocol: Lean 4", `spec/languages/lean4.md`.

[ITREES]
: Xia, L., Zakowski, Y., He, P., Hur, C., Malecha, G., Pierce, B., and S. Zdancewic, "Interaction
  Trees: Representing Recursive and Impure Programs in Coq", POPL 2020,
  <https://doi.org/10.1145/3371119>.

## Appendix A. A Binding for `lean4` (Informative)

Note: This sketch shows the shape of a binding (Section 7). It is not normative, and its names
are placeholders for definitions that a `lean4` binding would fix, as kernel-form definitions with
content hashes.

```lean
inductive Data where
  | uint  (n : Nat)
  | bytes (b : ByteArray)
  | text  (s : String)
  | array (xs : List Data)
  | map   (kvs : List (String × Data))

inductive Action where
  | request (use : Nat) (operation : String) (args : Data)
  | halt    (result : Data)

inductive Event where
  | requested (use : Nat) (operation : String) (args : Data)
  | answered  (response : Data)
  | halted    (result : Data)

structure Machine where
  State  : Type
  start  : Data → State × Action
  resume : State → Data → State × Action
```

The traces of Section 5 are an inductive predicate `Machine.Trace m input : List Event → Prop`,
and the host goal derived from an effects goal with `n` uses, whose `i`-th use permits the
operations `ops i`, and whose `ensures` is `E : Data → List Event → Prop`, is

```lean
{ m : Machine //
    ∀ input t, m.Trace input t →
      (∀ u o a, Event.requested u o a ∈ t → u < n ∧ o ∈ ops u) ∧ E input t }
```

A construction's term is a term of that type. A node evaluates `start` and `resume` with the
compiled code of the release that the binding names, which the binding then places in the trusted
base. A machine that is a planner keeps its sketch and its open holes in `State`, as data, and the
goals and constructions it handles are `Data`, since every object is a map in the profile.

Note: This is the "free monad as a state machine" of [ITREES], with the continuation made into
data, so that a run can be suspended and replayed.
