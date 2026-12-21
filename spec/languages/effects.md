# Cronch Federation Protocol: Effects (`effects`)

**Version:** 1\
**Status:** Draft

## Abstract

This document defines `effects`, the language family ([CORE], Section 4.1) of **effect
signatures**, which declare operations and the shapes of their arguments and responses in CDDL
[RFC8610]. It also states, for every language, what an effectful program is: a state machine that
emits requests and is resumed with responses, and a **program goal**, which names the operations
that a program may request and a property that every run of it satisfies. A language that has
programs, such as `lean4` [LEAN4], defines its program goals itself, and a program is checked by
that language's checker. How a program is run is the subject of `effects/v1` [EFFECTS-V1].

## Status of This Document

This document is a draft for discussion, and is subject to change. Implementations based on it
should expect incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

This document specifies the family's forms and its language: the encoding of effect signatures,
and what its checkers decide of them (Sections 2 and 3). It also specifies what a program goal
states (Section 4), the semantics of a program as a machine (Section 5), and what a language that
has programs specifies (Section 6).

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

Program goal
: A goal, in a language that has programs, that states the operations a program may use, and the
  property its runs satisfy (Section 4).

Machine
: The semantics of a program: an initial step, and a step that resumes it with a response
  (Section 5).

Trace
: The sequence of events of a run of a machine: each request, each response, and the result
  (Section 5).

## 2. Languages

This document defines the language family `effects`: a language family object ([CORE],
Section 4.1) whose `name` is `"effects"` and whose `forms` are the bytes of
`spec/languages/effects.cddl`, and its one language, whose `prelude` is empty:

```cddl
effects-prelude = { "type": "effects/prelude" }
```

`vectors/objects.json` gives the content hashes of the family and of the language. Its definitions
are effect signatures. It has no goals and no constructions.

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

The `body` of an effect signature is the form `effects/signature` ([CORE], Section 7.1). It
contains no link.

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

## 4. Program Goals

A **program goal** is a goal, in a language that has programs (Section 6), that states:

- its **uses**: the operations that a program may request, grouped by the effect signature that
  declares them, each signature named by its content hash. The uses MAY be empty: the goal is then
  of a pure program, which halts without requesting anything; and
- a **property** of an input and a trace (Section 5).

A construction satisfies a program goal if its term is a machine for which every trace, for every
input, satisfies:

1. **Uses.** Each request in the trace names the signature of a use of the goal, and one of that
   use's operations; and
2. **Property.** The property holds of the input and the trace.

Note: The uses are the capabilities of the program, named in its type, as a list that a node reads
without the language's toolchain. A runner compares them with a grant ([EFFECTS-V1], Section 8)
before it runs anything.

Note: The set of traces is closed under prefixes (Section 5), so condition 2 is a safety property:
it holds of every run, however early a runner stops it ([EFFECTS-V1], Section 8). A property that a
run eventually halts is not one that a trace can show, and this document does not state one.

Note: With no uses, every program, pure or effectful, is stated and run the same way. A pure
`double` is `start(n) = halt(2 * n)`, under the property that every trace is a prefix of
`[halted(2 * n)]`, and any grant, the empty one included, covers its goal.

## 5. Machines

A machine is a pair of functions over a state, whose type the program chooses:

- `start(input)`, which returns a state and an action; and
- `resume(state, response)`, which returns a state and an action.

An **action** is either a request, of an operation, named by its signature's content hash and its
name, with arguments that are data; or a halt, with a result that is data. The input, each response
and the result are data.

A **trace** of a machine for an input is a sequence of events, each:

- `requested(signature, operation, args)`;
- `answered(response)`; or
- `halted(result)`.

The **event** of an action is `requested(signature, operation, args)` for a request, and
`halted(result)` for a halt. The traces of a machine for an input are the smallest set that contains
the empty sequence and:

- the sequence of one event, that of the action of `start(input)`; and
- for each trace `t` that ends in a request, whose state after its last action is `s`, and for every
  datum `r`: `t` followed by `answered(r)`, and `t` followed by `answered(r)` and the event of the
  action of `resume(s, r)`.

A run follows one trace, from its start, and is stopped or halts at one of its events.

Note: The response in a trace is any datum, not only one that matches the operation's response rule,
so a language need not reason about CDDL. A runner never resumes a machine with a response that does
not match ([EFFECTS-V1], Section 8), so a program loses nothing by handling only the responses it
expects and halting otherwise.

Note: A machine's state is a value of the program's language, not a closure. A runner may therefore
suspend a run, move it, or keep it across a restart; and replaying a transcript ([EFFECTS-V1],
Section 6.2) needs only the program, the input and the responses.

## 6. Languages with Programs

A language **has programs** if its language definition specifies:

1. its program goals (Section 4), and how a node reads a program goal's uses, which MUST need no
   more than the goal object and the references of that language's own declarations;
2. the values that represent data, events and machines, as Section 5 describes them;
3. how a node evaluates the initial step and the resuming step of a machine, which MUST be
   deterministic: the same machine, input and responses always produce the same requests and
   result; and
4. how data is converted to and from the values that represent it, which MUST be a bijection
   between data and those values.

Note: `lean4` has programs ([LEAN4], Section 10).

## 7. Security Considerations

**Shapes, not truth.** An effect signature states the shapes of responses, not what an operation
does. A proof about a program holds for every response, so an executor that responds falsely
cannot make a program violate its goal. It can make the program act on false information.

**Arguments carry data.** The uses of a goal bound which operations a program requests, not what it
sends in their arguments. A goal that must not disclose some input states so in its property.

**Trust in the language.** A program is checked by its language's checker, and run by its
language's evaluation, which that language places in the trusted base of every run.

## 8. References

### 8.1. Normative References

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

### 8.2. Informative References

[EXECUTION]
: "Cronch Federation Protocol: Execution of Effects", version 1, `spec/execution-v1.md`.

[LEAN4]
: "Cronch Federation Protocol: Lean 4", `spec/languages/lean4.md`.
