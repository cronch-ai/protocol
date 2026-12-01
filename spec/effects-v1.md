# Cronch Federation Protocol: Effectful Programs (`effects/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `effects/v1`, an extension to the core of the Cronch federation protocol
by which a program that acts in the world is stated as a goal, constructed and checked like any
other, and then run. An effectful program is a state machine: a pure step function that emits a
**request**, an operation of an **effect signature** with its arguments, and is resumed with the
**response**, until it halts with a result. The operations that a program may request are named in
its goal, so a party that grants fewer cannot run it. A **runner**, chosen by the party on whose
behalf the program runs, checks the program before it starts, checks each request against a
**grant** and a budget before it performs it, and records every request and response in a
**transcript**, a Merkle tree from which anyone holding the program can replay the run. The
extension also defines the **federation signature**, whose operations let a program propose,
delegate and run work over the protocol itself, so that a planner is an effectful program and
planners can run planners.

## Status of This Document

This document is a draft for discussion, and is subject to change. It has no test vectors yet,
and no implementation. Implementations based on it should expect incompatible revisions before
version 1 of the core is finalized. Section 12 lists the questions that it leaves open.

## 1. Introduction

### 1.1. Scope

No core message causes a node to act in the world ([CORE], Section 1.4), and `execution/v1`
[EXECUTION] performs one operation at a time. Neither says how a program that acts is stated,
which operations it may perform, what may be proved about the operations it performs, or what
the party that runs it must check. This document specifies each of these:

- the `effects@1` language (Section 3), in which an **effect signature** declares operations and
  the shapes of their arguments and responses in CDDL [RFC8610], and an **effects goal** states
  the operations a program may use and a property that every run of it satisfies, in a **host**
  language such as `lean4` [LEAN4];
- the **machine** (Section 4): the semantics of an effectful program, independent of its host;
- the **run** (Section 6): a call that asks a runner to run a program under a grant, and the
  signed **outcome** that answers it;
- the **transcript** (Section 7): the record of a run, from which it is replayed;
- **metering** (Section 8): how a run's consumption is counted against `budget/v1` [BUDGET];
- the checks that a **runner** makes (Section 9); and
- the **federation signature** (Section 10), whose operations are calls of this protocol.

The following are outside its scope: the binding of `effects@1` to each host language, which the
host's language definition specifies (Section 3.4); the meaning of the operations of any signature
other than the federation signature; the format of capabilities ([EXECUTION], Section 1.1); and the
association of runners' keys with runners.

`effects-v1.cddl`, which accompanies this document, defines the structure of the language's typed
forms, of the extension's call, result and transcript entries, and of the federation signature's
arguments and responses, in CDDL [RFC8610]. It is normative, together with the requirements in
this document that CDDL cannot express. It refers to the rules `hash`, `spec-lang`, `goal`,
`construction` and `failure` of `core.cddl`, `unit` and `amount` of `budget-v1.cddl`, and
`receipt`, `public-key` and `signature` of `execution-v1.cddl`.

Note: Proofs and pure programs need only the core: a goal, constructions, and a checker. An
effectful program needs the same, and in addition a party that performs its requests. This
document keeps the two apart, as [EXECUTION] does: everything up to an accepted program is solved
and checked by the core (Section 3), and only a run (Section 6) acts.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, in [BUDGET], Section 1.3, and in
[EXECUTION], Section 1.3, and the following:

Data
: A data item in the encoding profile of [CORE], Section 2: an unsigned integer, a byte string, a
  text string, an array of data, or a map from text strings to data.

Effect signature
: A definition in `effects@1` that declares operations (Section 3.1).

Operation
: A named action of an effect signature, with the CDDL rules that its arguments and its response
  match, and its safety (Section 3.1).

Host
: The language in which an effectful program, and the property it satisfies, are written
  (Section 3.4).

Effects goal
: A goal in `effects@1`: the operations a program may use, and the property its runs satisfy
  (Section 3.2).

Program
: A complete construction of an effects goal that the runner's checker accepts.

Machine
: The semantics of a program: an initial step, and a step that resumes it with a response
  (Section 4).

Request, Response
: An operation, with its arguments, that a machine emits; and the data with which it is resumed.

Trace
: The sequence of events of a run of a machine: each request, each response, and the result
  (Section 4).

Runner
: A node that runs programs in answer to `effects/v1:run` (Section 6).

Grant
: The operations that a principal permits a run to request, with the executor that performs each
  (Section 5).

Transcript
: The runner's record of a run, as a Merkle tree of entries (Section 7).

Outcome
: The runner's signed statement of how a run ended, with the head of its transcript (Section 6.2).

## 2. Overview

Note: A principal wants a program that pays overdue invoices, and that never pays an invoice
twice. It states an effects goal: the program may use the operations `list_invoices` and `pay` of
a signature for its accounting system, and every trace of it requests `pay` at most once per
invoice. Nodes solve the goal with `solve`, as they would any other, and the principal checks the
construction it receives, with the host's checker, as it would any other. The construction is then
a program. The principal sends `effects/v1:run` to a runner it chooses, with an input and a grant
that permits those two operations, each through an executor it chooses. The runner checks that the
program is accepted and not revoked, and that its goal uses no operation that the grant does not
permit. It then steps the machine: at each request, it checks the request against the grant and the
budget, has the executor perform it with `execution/v1:perform`, records the request and the
receipt in the transcript, and resumes the machine with the response. When the machine halts, or
the runner stops it, the runner signs an outcome with the result and the head of the transcript.
The property that the goal states holds of the run's trace, because it holds of every trace of the
program, whatever the responses.

## 3. The `effects@1` Language

`effects@1` is a language definition ([CORE], Section 7) whose `spec_lang` is `"effects@1"`. Its
definitions are effect signatures, and its goals are effects goals. Its constructions are terms of
the host language, which the host checks.

### 3.1. Effect Signatures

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
  consume, in addition to `effects/v1:requests` (Section 8).

An effect signature is well-formed, and its language's checker accepts it, if it matches the rule
`effects-signature`, its `cddl` is valid CDDL as the above requires, and every rule that it names
exists. Arguments and responses are data, and a rule that no data matches, such as one that
requires a floating-point number, is permitted but cannot be satisfied.

Note: An effect signature states only shapes. What an operation does is stated in prose, by
whoever defines the signature, and is trusted of the executor that performs it ([EXECUTION],
Section 7). A proof about a program holds for every response of the right shape (Section 4), so it
does not rest on that prose.

Note: Showing output to a person, and asking a person to approve a step, are operations like any
other. A signature for them is a separate document.

### 3.2. Effects Goals

```cddl
effects-goal = {
  "type": "effects/goal",
  "host": spec-lang,
  "uses": [+ use],
  "ensures": bstr,
}

use = {
  "signature": hash,
  "operations": [+ operation-name],
}
```

The `spec` of an effects goal is the typed form `effects/goal`.

`host`
: The `spec_lang` of the host language (Section 3.4). It MUST NOT be `"effects@1"`.

`uses`
: The operations that the program may request, grouped by the content hash of the effect
  signature that declares them. Each `signature` MUST be the content hash of a well-formed effect
  signature, and the uses MUST appear in strictly ascending bytewise order of it. Each use's
  `operations` MUST be operations that its signature declares, in strictly ascending order of their
  encodings.

`ensures`
: A specification in a form of the host language, which the host binding (Section 3.4) reads as a
  property of an input and a trace.

The goal's `context` MUST consist of exactly the signature of each use and the content hashes
that `ensures` cites, as the host language finds them.

`effects/v1` defines no identity function ([CORE], Section 7). An effects goal's identity hash for
`reuse/v1` is its content hash.

Note: The uses are the capabilities of the program, named in its type, as a list that a node reads
without the host's toolchain. A runner compares them with a grant (Section 9) before it runs
anything.

### 3.3. Constructions, Composition and Acceptance

The `term` of a construction of an effects goal is in a form of the host language, and its holes
are goals of the host language. Composition is the host's composition.

A complete construction `C` satisfies an effects goal `G` if and only if the construction with the
same `term`, `holes` and `deps` satisfies the host goal that the host binding derives from `G`.
That goal states that the term is a machine (Section 4) for which every trace, for every input,
satisfies:

1. **Uses.** Each request in the trace names a use of `G`, by its index in `uses`, and one of that
   use's `operations`; and
2. **Ensures.** The property that `ensures` states holds of the input and the trace.

A partial construction, with a filling, satisfies `G` if and only if the composed construction
does.

Note: The set of traces is closed under prefixes (Section 4), so condition 2 is a safety property:
it holds of every run, however early the runner stops it (Section 9). A property that a run
eventually halts is not one that a trace can show, and this document does not state one.

### 3.4. Host Bindings

A language is a **host** of `effects@1` if its language definition specifies a binding, which
states:

1. the host types that represent data, events and machines, as Section 4 describes them;
2. the host goal that it derives from an effects goal, and so the obligation of Section 3.3;
3. how a node evaluates the initial step and the resuming step of a machine, which MUST be
   deterministic: the same machine, input and responses always produce the same requests and
   result; and
4. how data is converted to and from its host representation, which MUST be a bijection between
   data and the host values that represent it.

Note: This document binds no host. Appendix A sketches a binding for `lean4`, which belongs in
`spec/languages/lean4.md`.

## 4. Machines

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
for a halt. The traces of a machine for an input are the smallest set that contains the empty sequence and:

- the sequence of one event, that of the action of `start(input)`; and
- for each trace `t` that ends in a request, whose state after its last action is `s`, and for every
  datum `r`: `t` followed by `answered(r)`, and `t` followed by `answered(r)` and the event of the
  action of `resume(s, r)`.

A run follows one trace, from its start, and is stopped or halts at one of its events.

Note: The response in a trace is any datum, not only one that matches the operation's response
rule, so a host need not reason about CDDL. A runner never resumes a machine with a response that
does not match (Section 9), so a program loses nothing by handling only the responses it expects
and halting otherwise.

Note: A machine's state is data of the host, not a closure. A runner may therefore suspend a run,
move it, or keep it across a restart; and replaying a transcript (Section 7.2) needs only the
program, the input and the responses.

## 5. Grants

```cddl
grant = [* permission]

permission = {
  "signature": hash,
  "operations": [+ operation-name],
  ? "executor": public-key,
  ? "capability": bstr,
}
```

A grant states what a principal permits a run to request. Its permissions MUST appear in strictly
ascending bytewise order of `signature`, and each permission's `operations` in strictly ascending
order of their encodings.

`signature`
: The content hash of an effect signature.

`operations`
: The operations of that signature that the run may request.

`executor`
: The key of the executor that performs those operations ([EXECUTION], Section 3). A permission for
  the federation signature (Section 10) has none, since the runner performs its operations itself,
  and every other permission MUST have one.

`capability`
: Optional. The `capability` that the runner sends to the executor with each `perform`
  ([EXECUTION], Section 3).

A grant **covers** an effects goal if, for every use of the goal, the grant has a permission for
the use's signature whose `operations` include every operation of the use.

A grant **attenuates** another if every permission of the first is a permission of the second with
the same `signature`, `executor` and `capability`, and with `operations` that are a subset of the
second's.

## 6. Runs

### 6.1. The Run Call

```cddl
run = {
  "type": "effects/v1:run",
  "program": hash,
  "input": any,
  "grant": grant,
}
```

`effects/v1:run` is a call ([CORE], Section 6.5). It requests that the receiver, as a runner, run
the program whose content hash is `program` on `input`, under `grant`. It permits the result
`effects/v1:outcome` (Section 6.2) and a failure (Section 11).

The envelope of a run MUST carry `signed/v1` [SIGNED], and `signed/v1` MUST be required in it. Its
signer is the run's **principal**. A run MAY carry `budget/v1`, which limits the run (Section 8),
and `deadline/v1` [DEADLINE], after which the runner stops it.

A requester SHOULD send a run only to a runner that the principal has chosen, and SHOULD name that
runner's key as the `audience` of its signature ([SIGNED], Section 2). A node that receives a run
that it will not itself run SHOULD NOT send it to another node.

A receiver that implements this extension MUST discard, without responding, a message whose call
or result has a `type` qualified by `effects/v1` and does not match the rules of this document,
and a run in whose envelope `signed/v1` is not required.

A run may take longer than a requester waits for a response. The run's request hash ([CORE],
Section 6) identifies it, and a runner that receives the same envelope again MUST NOT start a
second run of it. It SHOULD answer with the run's outcome once it has one.

### 6.2. Outcomes

```cddl
outcome = {
  "type": "effects/v1:outcome",
  "request": hash,
  "program": hash,
  "end": end,
  "transcript": tree-head,
  "spent": spent,
  "runner": public-key,
  "signature": signature,
}

end = { "result": any } / { "stopped": failure }

spent = { * unit => amount }

tree-head = {
  "size": uint,
  "root": bstr .size 32,
}
```

`request`
: The request hash of the run.

`program`
: The content hash of the program.

`end`
: How the run ended: `result`, if the machine halted, with its result; or `stopped`, if the runner
  stopped it (Section 9.3), with the reason.

`transcript`
: The head of the run's transcript (Section 7): the number of its entries, and its Merkle tree
  hash.

`spent`
: The runner's count of the run's consumption, in every unit that it counted (Section 8).

`runner`
: The runner's Ed25519 public key, encoded as in [SIGNED], Section 2.

`signature`
: The Ed25519 signature [RFC8032] of the outcome's signed bytes under `runner`.

The **signed bytes** of an outcome are the concatenation of the 26-byte domain-separation prefix
consisting of the ASCII characters `cronch/effects/v1/outcome` followed by one byte of value zero,
and the encoding, in the profile of [CORE], Section 2, of the outcome without `signature`. A runner
signs them as [SIGNED], Section 4, specifies for an envelope.

A requester MUST discard a response whose result is an outcome if the response does not answer a
run, if the outcome's `request` is not that run's request hash, if its `program` is not the run's
`program`, or if its signature does not verify under `runner`, by the conditions 2 to 6 of
[SIGNED], Section 5, applied to the outcome's signed bytes. A requester SHOULD also confirm that
`runner` is the key of the runner to which it sent the run.

An outcome is an attestation, as a receipt is ([EXECUTION], Section 4): it is not an object, and
not a checked result. Its result is checked only as far as the program's goal states a property of
it, and the transcript replayed (Section 7.2).

## 7. Transcripts

### 7.1. Entries

```cddl
entry = started / requested / answered / halted / stopped

started = {
  "type": "effects/v1:started",
  "run": hash,
  "program": hash,
  "input": any,
}

requested = {
  "type": "effects/v1:requested",
  "use": uint,
  "operation": operation-name,
  "args": any,
}

answered = {
  "type": "effects/v1:answered",
  "response": any,
  ? "receipt": receipt,
}

halted = {
  "type": "effects/v1:halted",
  "result": any,
}

stopped = {
  "type": "effects/v1:stopped",
  "reason": failure,
}
```

A run's transcript is a sequence of entries. The first is `started`, with the run's request hash,
program and input. Each event of the run's trace (Section 4) follows, as the entry of the same name
and content, in order. The last entry of the transcript of a run that the runner stopped is
`stopped`, with the reason. An `answered` entry for an operation that an executor performed
carries the executor's receipt ([EXECUTION], Section 4).

The **head** of a transcript of `n` entries is its size, `n`, and the Merkle tree hash of the
encodings of its entries, in the profile of [CORE], Section 2, as [RFC9162],
[Section 2.1.1](https://www.rfc-editor.org/rfc/rfc9162#section-2.1.1), defines it with SHA-256
[FIPS180-4]. A runner SHOULD answer a request for a proof that an entry is in a transcript, or
that one head extends another, with the proofs of [RFC9162],
[Section 2.1.3](https://www.rfc-editor.org/rfc/rfc9162#section-2.1.3) and
[Section 2.1.4](https://www.rfc-editor.org/rfc/rfc9162#section-2.1.4); the calls for them are left
to a later draft (Section 12).

A runner MUST append each `requested` entry before it performs the request, and each `answered`
entry before it resumes the machine with the response.

Note: The transcript is the run's request log, and its head commits to it. A principal can keep
an outcome and show a single request, with its proof, to a third party, as `revocation/v1` does
for its log [REVOCATION].

### 7.2. Replay

A transcript **replays** for a program if, beginning with `start(input)` for the input of its
`started` entry, each action of the machine, evaluated as the host binding specifies, is the next
entry of the transcript, and each `answered` entry's response resumes the machine to produce the
following action, until the transcript ends. A transcript that ends in `stopped` replays if the
entries before it do.

Any node that holds the program, and trusts the host binding's evaluation, can decide whether a
transcript replays. A runner MUST produce only transcripts that replay. A node that finds that a
transcript with a valid outcome does not replay has evidence that the runner, or the host's
evaluation, is faulty.

Note: Replay confirms what the program requested, and that it requested nothing else. It does not
confirm the responses, which are attested by the executors' receipts, or which an executor could
have answered differently. The property of the goal holds of the trace whatever the responses were
(Section 3.3).

## 8. Metering

This extension defines two units of `budget/v1` ([BUDGET], Section 3):

`effects/v1:steps`
: The number of times that the runner evaluates `start` or `resume`, in the run and in every run
  that it starts in order to answer it (Section 10.3).

`effects/v1:requests`
: The number of requests that the runner performs, in the run and in every run that it starts in
  order to answer it.

The other units of `budget/v1` count as [BUDGET], Section 3, specifies, as consumed in answering
the run: `budget/v1:calls` counts each `perform`, each `solve` and each other call that the runner
sends, and a unit of money counts what the runner accounts as its cost and what it pays to
executors and other nodes.

A runner that answers a run with a budget **enforces** it: unlike a responder of [BUDGET],
Section 5, which may only be asked to observe a budget, a runner is chosen and trusted by the
principal. A runner:

- MUST NOT evaluate a step once the consumption of `effects/v1:steps` has reached its limit;
- MUST NOT perform a request once the consumption of any unit has reached its limit, nor a request
  of an operation that lists in `units` a unit whose limit it has reached;
- SHOULD NOT perform a request that it expects to exceed a limit; and
- when it does not perform a request, or evaluate a step, for one of these reasons, MUST stop the
  run with the reason `budget/v1:exhausted` and a detail that names the unit ([BUDGET], Section 7).

A run whose budget requires a unit that the runner does not count fails as [BUDGET], Section 5,
specifies. A runner MUST count `effects/v1:steps` and `effects/v1:requests`.

Note: Enforcement is meaningful here because a runner counts what it does itself. What it pays to
others is counted as they report it, and is advisory to the same extent as [BUDGET].

## 9. Processing by the Runner

A runner is in the trusted base of every run it answers. This section states what it checks.

### 9.1. Before a Run

A runner that receives a run MUST NOT perform any of its requests unless:

1. the run's envelope is signed, and `signed/v1` required, as Section 6.1 requires;
2. `program` is the content hash of a complete construction of an effects goal, which the runner
   holds, and which a checker that the runner trusts has accepted (Section 3.3);
3. no object in the program's reference closure, which includes its goal and the goal's
   signatures, is tainted with respect to the logs that the runner honors and its latest
   checkpoint of each ([REVOCATION], Section 4), if the runner implements `revocation/v1`;
4. the grant is well-formed (Section 5), and covers the program's goal; and
5. the input is data.

Otherwise it responds with a failure (Section 11), and does not start the run.

### 9.2. At Each Step

A runner evaluates `start`, and then `resume`, as the host binding specifies. Before it performs
a request `requested(use, operation, args)`, it MUST check that:

1. `use` is the index of a use of the program's goal, and `operation` one of that use's
   operations;
2. the grant permits `operation` for the use's signature;
3. `args` matches the operation's `args` rule;
4. the budget allows it (Section 8); and
5. if the operation is not `safe`, nothing in the program's reference closure has become tainted
   since the run began, with respect to its latest checkpoints.

It then performs the request: an operation of the federation signature as Section 10 specifies,
and any other operation by sending `execution/v1:perform` [EXECUTION] to the permission's executor,
with the permission's capability, the request's arguments encoded in the profile of [CORE],
Section 2, and as `idempotency_key` the SHA-256 digest of the encoding of the array of the run's
request hash and the index of the `requested` entry in the transcript.

It MUST resume the machine only with a response that matches the operation's `response` rule. A
`perform` answered by a failure ([EXECUTION], Section 6) is not a response: the runner MAY send the
`perform` again, and otherwise stops the run with that failure's reason.

Note: The idempotency key is a function of the run and the position of the request, so a runner
that restarts, and replays the transcript to recover its machine, sends the same key for a request
that it may already have sent, and the executor does not perform it twice ([EXECUTION], Section 5).

Note: Checks 1 and 2 cannot fail for a program that its checker accepted under a grant that covers
its goal. A runner makes them anyway, since a defect in the host's evaluation, or in its checker,
would otherwise let a request through that no proof covers.

### 9.3. Stopping

A runner stops a run, appends `stopped` with the reason, and answers with an outcome whose `end`
is that reason, if:

- a check of Section 9.2 fails: with `effects/v1:denied` for checks 1 and 2, `effects/v1:ill_formed`
  for check 3 or for a response that does not match its rule, `budget/v1:exhausted` for check 4,
  and `effects/v1:revoked` for check 5;
- the deadline of the run passes: with `deadline/v1:expired` [DEADLINE];
- the host's evaluation of a step fails, for example because it exceeds the runner's bounds on
  memory: with `refused`; or
- the principal, or the runner's own policy, ends it: with `refused`.

A runner SHOULD NOT stop a run between performing a request and appending its `answered` entry.

## 10. The Federation Signature

The **federation signature** is the effect signature whose `cddl` is the empty string and whose
`operations` are those of this section. Its arguments and responses are rules of
`effects-v1.cddl`. Its content hash is fixed by its encoding, and identifies it in uses and grants
like any other.

A runner performs its operations itself, as a requester of this protocol. They are the operations
that a planner needs: to ask a node for a candidate, to have a goal solved and checked, and to run
a program under part of its own grant. A program that uses them is a planner, and a planner can run
planners (Section 10.3).

```cddl
limited = { "goal": goal, ? "limits": spent }
```

Each operation that sends a call takes `limits`, a budget for that call. The runner sends the call
with `budget/v1`, each of whose limits is the lesser of the one that `limits` gives and the run's
remaining amount of that unit; with no `limits`, the call's limits are the run's remaining amounts
([BUDGET], Section 5.1). The call's consumption counts towards the run's.

### 10.1. propose

```cddl
propose-args = limited
propose-response = construction / failure
```

`propose` has the safety `safe`, and may consume every unit. The runner sends `solve` for `goal`
to a node of its choosing, such as a model or another runner, and responds with the result. The
response is not checked: it may be partial, and need not satisfy its goal. The runner discards it,
and responds with a failure with the reason `unsolved`, only as [CORE], Section 6.3, requires.

### 10.2. delegate

```cddl
delegate-args = limited
delegate-response = construction / failure
```

`delegate` has the safety `safe`, and may consume every unit. The runner obtains a complete
construction for `goal`, by any means: from its own store, by `reuse/v1`, or by sending `solve`
and solving the holes of what it receives. It responds with the construction only if a checker
that it trusts accepts it, and nothing in its reference closure is tainted. Otherwise it responds
with a failure.

Note: `propose` is a model's word, and `delegate` is the runner's check. A planner proposes a
sketch, delegates each of its holes, and halts with the composition, which its own goal can
require to satisfy the goal it was given.

### 10.3. run

```cddl
run-args = {
  "program": hash,
  "input": any,
  "grant": grant,
  ? "limits": spent,
}
run-response = outcome / failure
```

`run` has the safety `unsafe`, and may consume every unit. The runner runs the program on the input
under the grant, as it would answer `effects/v1:run`, with the run's principal as principal and
with the budget of Section 10, and responds with that run's outcome. It MUST respond with a failure
with the reason `effects/v1:denied`, and not run the program, if the grant does not attenuate the
run's own grant.

A run that `run` starts is a **child** of the run that requested it. The child's transcript is
separate, and the parent's `answered` entry carries the child's outcome, which commits to the
child's transcript head. The child's consumption counts towards the parent's.

Note: This is the reflective tower [TOWER]: a program reifies a request, the runner above it decides
whether to perform it, and reflects the response back. A child has at most its parent's grant and
remaining budget, so authority and budget only shrink down the tower, and a principal can audit the
whole of it from the root outcome, by replaying each transcript in turn.

### 10.4. remaining

```cddl
remaining-args = {}
remaining-response = spent
```

`remaining` has the safety `safe`, and consumes only `effects/v1:requests`. The runner responds
with the run's remaining amount of each unit of its budget.

## 11. Failure Reasons

This extension defines the following failure reasons ([CORE], Section 5.3). A failure with one of
them MAY carry a `detail`, which, if present, MUST be UTF-8 text [RFC3629] intended for people. A
receiver MUST NOT act on its content. A receiver that does not implement this extension treats each
reason as `unsolved`.

`effects/v1:rejected`
: The program is not a complete construction of an effects goal that the runner's checker accepts,
  or the runner cannot obtain it.

`effects/v1:denied`
: The grant does not cover the program's goal, or a request is outside the goal or the grant.

`effects/v1:revoked`
: An object in the program's reference closure is tainted.

`effects/v1:ill_formed`
: A request's arguments, or a response, do not match the operation's rule.

A runner answers a run that fails a check of Section 9.1 with a failure: `effects/v1:rejected` for
check 2, `effects/v1:revoked` for check 3, `effects/v1:denied` for check 4, and `refused`
otherwise. Once a run has started, the runner answers with an outcome, never a failure.

## 12. Open Issues

Note: This section lists what the draft leaves open, for discussion before it is revised.

- **Placement.** Section 3 is a language definition, which belongs in
  `spec/languages/effects.md`, with the rest staying here.
- **Host bindings.** The `lean4` binding (Appendix A) belongs in `spec/languages/lean4.md`, and
  waits for the changes to it that are in progress. A `verus` binding would make a Verus
  `fn` with a contract over the trace a program.
- **Long runs.** A run is answered once. `jobs/v1` applies only to `solve` ([JOBS], Section 2); it
  could apply to runs, with the transcript head as the job's head.
- **Transcript calls.** Calls for an entry with its inclusion proof, and for a consistency proof
  between two heads, as `revocation/v1` defines for its log ([REVOCATION], Section 6).
- **Capabilities.** A grant names an executor and opaque capability bytes. An established format
  for attenuable capabilities could replace them.
- **Effect models.** A signature states only shapes, so proofs hold for every response of the right
  shape. A signature could carry a host-language model that constrains responses, such as that a
  `read` returns what the last `write` wrote, which the executor is then trusted to honor.
- **Concurrency.** A machine makes one request at a time. Concurrent requests need a richer action,
  and a rule for their order in the transcript.
- **Termination.** No program is required to halt, and runs are bounded only by `effects/v1:steps`
  and the deadline.
- **Vectors.** None yet. They follow once this design is settled.

## 13. Security Considerations

**The trusted base of a run.** A run relies on the host's checker, which accepted the program; on
the host's evaluation, which must compute what the checker reasoned about; on the runner, which
checks every request; and on the executor of each operation, which acts in the world. The author of
the program, and the nodes that proposed and solved it, are not trusted. Replay (Section 7.2) lets
anyone check the runner's and the evaluation's part after the fact.

**Shapes, not truth.** An executor that responds falsely cannot make a program violate its goal,
since the goal holds for every response. It can make the program act on false information, within
the operations that it was granted.

**Arguments carry data.** A grant bounds which operations a program requests, not what it sends in
their arguments. A goal that must not disclose some input states so in `ensures`.

**Untrusted responses.** `propose` returns what an arbitrary node sent, including text written to
manipulate a model. A program that passes it on to a model should be proved to do only what its
goal permits, whatever that text says.

**Misdirection.** A run sent to a node other than the principal's runner may be run by that node,
under the principal's grant. This is why a run is signed, names its runner as audience, and is not
forwarded (Section 6.1).

**Revocation.** A program revoked during a run stops at its next request that is not safe
(Section 9.2). Requests already performed are not undone.

**Resource exhaustion.** A program may request as much as its budget allows. A runner SHOULD
require a budget that limits `effects/v1:steps`, and bound the memory and time of each step.

**Disclosure.** An outcome, and a transcript, disclose the run's input, requests and responses to
any party to which they are shown.

## 14. References

### 14.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[BUDGET]
: "Cronch Federation Protocol: Budgets", version 1, `spec/budget-v1.md`.

[DEADLINE]
: "Cronch Federation Protocol: Deadlines", version 1, `spec/deadline-v1.md`.

[EXECUTION]
: "Cronch Federation Protocol: Execution of Effects", version 1, `spec/execution-v1.md`.

[REVOCATION]
: "Cronch Federation Protocol: Revocation", version 1, `spec/revocation-v1.md`.

[SIGNED]
: "Cronch Federation Protocol: Signed Messages", version 1, `spec/signed-v1.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3629]
: Yergeau, F., "UTF-8, a transformation format of ISO 10646", STD 63, RFC 3629, November 2003,
  <https://www.rfc-editor.org/info/rfc3629>.

[RFC8032]
: Josefsson, S. and I. Liusvaara, "Edwards-Curve Digital Signature Algorithm (EdDSA)", RFC 8032,
  January 2017, <https://www.rfc-editor.org/info/rfc8032>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

[RFC9110]
: Fielding, R., Ed., Nottingham, M., Ed., and J. Reschke, Ed., "HTTP Semantics", STD 97, RFC 9110,
  June 2022, <https://www.rfc-editor.org/info/rfc9110>.

[RFC9162]
: Laurie, B., Messeri, E., and R. Stradling, "Certificate Transparency Version 2.0", RFC 9162,
  December 2021, <https://www.rfc-editor.org/info/rfc9162>.

### 14.2. Informative References

[JOBS]
: "Cronch Federation Protocol: Jobs", version 1, `spec/jobs-v1.md`.

[LEAN4]
: "Cronch Federation Protocol: Lean 4", `spec/languages/lean4.md`.

[ITREES]
: Xia, L., Zakowski, Y., He, P., Hur, C., Malecha, G., Pierce, B., and S. Zdancewic, "Interaction
  Trees: Representing Recursive and Impure Programs in Coq", POPL 2020,
  <https://doi.org/10.1145/3371119>.

[TOWER]
: Smith, B., "Reflection and Semantics in Lisp", POPL 1984, <https://doi.org/10.1145/800017.800513>.

## Appendix A. A Binding for `lean4` (Informative)

Note: This sketch shows the shape of a binding (Section 3.4). It is not normative, and its names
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

The traces of Section 4 are an inductive predicate `Machine.Trace m input : List Event → Prop`,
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
