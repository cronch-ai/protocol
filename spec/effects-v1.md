# Cronch Federation Protocol: Effectful Programs (`effects/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `effects/v1`, an extension to the core of the Cronch federation protocol
by which an effectful program is run. A program is stated and checked in the `effects` language:
a state machine whose step function emits a **request**, an operation of an **effect signature**
with its arguments, and is resumed with the **response**, until it halts with a result. The
operations that a program may request are named in its goal, so a party that grants fewer cannot
run it. A **runner**, chosen by the party on whose
behalf the program runs, checks the program before it starts, checks each request against a
**grant** and a budget before it performs it, and records every request and response in a
**transcript**, a Merkle tree from which anyone holding the program can replay the run. The
extension also defines the **federation signature**, whose operations let a program propose,
delegate and run work over the protocol itself, so that a planner is an effectful program and
planners can run planners.

## Status of This Document

This document is a draft for discussion, and is subject to change. It has no test vectors yet,
and no implementation. Implementations based on it should expect incompatible revisions before
version 1 of the core is finalized. Section 11 lists the questions that it leaves open.

## 1. Introduction

### 1.1. Scope

No core message causes a node to act in the world ([CORE], Section 1.4), and `execution/v1`
[EXECUTION] performs one operation at a time. The `effects` language [EFFECTS] states a program
that acts, the operations it may request, and what every run of it satisfies. This document
specifies how such a program is run, and what the party that runs it must check:

- **programs** (Section 3), as the `effects` language defines them;
- **grants** (Section 4): the operations a principal permits a run to request;
- the **run** (Section 5): a call that asks a runner to run a program under a grant, and the
  signed **outcome** that answers it;
- the **transcript** (Section 6): the record of a run, from which it is replayed;
- **metering** (Section 7): how a run's consumption is counted against `budget/v1` [BUDGET];
- the checks that a **runner** makes (Section 8); and
- the **federation signature** (Section 9), whose operations are calls of this protocol.

The following are outside its scope: the binding of `effects` to each host language, which the
host's language definition specifies ([EFFECTS], Section 7); the meaning of the operations of any
signature other than the federation signature; the format of capabilities ([EXECUTION], Section
1.1); and the association of runners' keys with runners.

`effects-v1.cddl`, which accompanies this document, defines the structure of the extension's call,
result and transcript entries, and of the federation signature's arguments and responses, in CDDL
[RFC8610]. It is normative, together with the requirements in this document that CDDL cannot
express. It refers to the rules `hash`, `goal`, `construction` and `failure` of `core.cddl`, `unit`
and `amount` of `budget-v1.cddl`, and `receipt`, `key` and `signatures` of
`execution-v1.cddl`.

Note: Proofs and pure programs need only the core: a goal, constructions, and a checker. An
effectful program needs the same, and in addition a party that performs its requests. This
document keeps the two apart, as [EXECUTION] does: everything up to an accepted program is solved
and checked by the core ([EFFECTS]), and only a run (Section 5) acts.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, in [BUDGET], Section 1.3, in
[EXECUTION], Section 1.3, and in [EFFECTS], Section 1.3, and the following:

Program
: A complete construction of an effects goal that the runner's checker accepts.

Request, Response
: An operation, with its arguments, that a machine emits; and the data with which it is resumed.

Runner
: A node that runs programs in answer to `effects/v1:run` (Section 5).

Grant
: The operations that a principal permits a run to request, with the executor that performs each
  (Section 4).

Transcript
: The runner's record of a run, as a Merkle tree of entries (Section 6).

Outcome
: The runner's signed statement of how a run ended, with the head of its transcript (Section 5.2).

## 2. Overview

Note: A principal wants a program that pays overdue invoices, and that never pays an invoice
twice. It states an effects goal: the program may use the operations `list_invoices` and `pay` of
a signature for its accounting system, and every trace of it requests `pay` at most once per
invoice. Nodes solve the goal with `solve`, as they would any other, and the principal checks the
construction it receives, with the host's checker, as it would any other. The construction is then
a program. The principal sends `effects/v1:run` to a runner it chooses, with an input and a grant
that permits those two operations, each through an executor it chooses. The runner checks that the
program is accepted, and that its goal uses no operation that the grant does not permit. It then
steps the machine: at each request, it checks the request against the grant and the budget, has
the executor perform it with `execution/v1:perform`, records the request and the receipt in the
transcript, and resumes the machine with the response. When the machine halts, or
the runner stops it, the runner signs an outcome with the result and the head of the transcript.
The property that the goal states holds of the run's trace, because it holds of every trace of the
program, whatever the responses.

```mermaid
sequenceDiagram
    autonumber
    participant P as Principal
    participant R as Runner
    participant E as Executor
    P->>R: effects/v1:run, signed: program, input and grant (Section 5.1)
    R->>R: the program is accepted, and its goal uses only operations the grant permits
    loop each request the machine makes
        R->>R: check the request against the grant and the budget
        R->>E: execution/v1:perform
        E-->>R: the receipt
        R->>R: append the request and the receipt to the transcript (Section 6)
        R->>R: resume the machine with the response
    end
    R-->>P: effects/v1:outcome, signed: how it ended, the transcript's head, the spend (Section 5.2)
```

## 3. Programs

A **program** is a complete construction of a goal in the `effects` language [EFFECTS] that the
runner's checker accepts. Its goal names the effect signatures and operations that it may request
(its **uses**), and a property, in a host language, that every trace of it satisfies, for every
input and every response ([EFFECTS], Section 6). Its term denotes a **machine** ([EFFECTS],
Section 5): `start(input)` and `resume(state, response)`, each of which returns a state and an
action, either a request `requested(use, operation, args)` or a halt `halted(result)`.

A program is also a complete construction of a **program goal** of a language that defines them,
such as `lean4` ([LEAN4], Section 10), that the runner's checker accepts. Its uses are those that
the language reads from the goal, and its machine's requests name a use's signature by its content
hash instead of by the use's index: `requested(signature, operation, args)`. In a transcript, such
a request's `use` is the index of the first use of the goal with that signature whose operations
include `operation`.

Everything up to a program is solved and checked by the core. This document specifies only how a
program is run.

## 4. Grants

```cddl
grant = [* permission]

permission = {
  "signature": hash,
  "operations": [+ operation-name],
  "executor": key,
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
: The key of the node that performs those operations: for an effect signature, the executor to
  which the runner sends `execution/v1:perform` ([EXECUTION], Section 3); for the federation
  signature, the node to which the runner sends the calls that its operations make (Section 9).
  It MAY be the runner's own key, and the runner then performs the operations, or answers the
  calls, itself.

`capability`
: Optional. The `capability` that the runner sends to the executor with each `perform`
  ([EXECUTION], Section 3).

A grant **covers** an effects goal or a program goal if, for every use of the goal, the grant has
a permission for the use's signature whose `operations` include every operation of the use.

A grant **attenuates** another if every permission of the first is a permission of the second with
the same `signature`, `executor` and `capability`, and with `operations` that are a subset of the
second's.

## 5. Runs

### 5.1. The Run Call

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
`effects/v1:outcome` (Section 5.2) and a failure (Section 10).

The envelope of a run MUST carry `signed/v1` [SIGNED], and `signed/v1` MUST be required in it. Its
signer is the run's **principal**. A run MAY carry `budget/v1`, which limits the run (Section 7),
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

### 5.2. Outcomes

```cddl
outcome = {
  "type": "effects/v1:outcome",
  "request": hash,
  "program": hash,
  "end": end,
  "transcript": tree-head,
  "spent": spent,
  "runner": key,
  "signature": signatures,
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
  stopped it (Section 8.3), with the reason.

`transcript`
: The head of the run's transcript (Section 6): the number of its entries, and its Merkle tree
  hash.

`spent`
: The runner's count of the run's consumption, in every unit that it counted (Section 7).

`runner`
: The runner's key ([SIGNED], Section 2).

`signature`
: The signatures of the outcome's signed bytes under `runner`, one by each of its public keys, as
  `signature` of [SIGNED], Section 2.

The **signed bytes** of an outcome are the concatenation of the 26-byte domain-separation prefix
consisting of the ASCII characters `cronch/effects/v1/outcome` followed by one byte of value zero,
and the encoding, in the profile of [CORE], Section 2, of the outcome without `signature`. A runner
signs them as [SIGNED], Section 4, specifies for an envelope.

A requester MUST discard a response whose result is an outcome if the response does not answer a
run, if the outcome's `request` is not that run's request hash, if its `program` is not the run's
`program`, or if its signatures do not verify under `runner`, by the conditions 1 and 2 of
[SIGNED], Section 5, applied to the outcome's signed bytes. A requester SHOULD also confirm that
`runner` is the key of the runner to which it sent the run.

An outcome is an attestation, as a receipt is ([EXECUTION], Section 4): it is not an object, and
not a checked result. Its result is checked only as far as the program's goal states a property of
it, and the transcript replayed (Section 6.2).

## 6. Transcripts

### 6.1. Entries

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
program and input. Each event of the run's trace ([EFFECTS], Section 5) follows, as the entry of the
same name and content, in order. The last entry of the transcript of a run that the runner stopped
is `stopped`, with the reason. An `answered` entry for an operation that an executor performed
carries the executor's receipt ([EXECUTION], Section 4).

The **head** of a transcript of `n` entries is its size, `n`, and the Merkle tree hash of the
encodings of its entries, in the profile of [CORE], Section 2, as [RFC9162],
[Section 2.1.1](https://www.rfc-editor.org/rfc/rfc9162#section-2.1.1), defines it with SHA-256
[FIPS180-4]. A runner SHOULD answer a request for a proof that an entry is in a transcript, or
that one head extends another, with the proofs of [RFC9162],
[Section 2.1.3](https://www.rfc-editor.org/rfc/rfc9162#section-2.1.3) and
[Section 2.1.4](https://www.rfc-editor.org/rfc/rfc9162#section-2.1.4); the calls for them are left
to a later draft (Section 11).

A runner MUST append each `requested` entry before it performs the request, and each `answered`
entry before it resumes the machine with the response.

Note: The transcript is the run's request log, and its head commits to it. A principal can keep
an outcome and show a single request, with its proof, to a third party.

### 6.2. Replay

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
([EFFECTS], Section 6).

## 7. Metering

This extension defines two units of `budget/v1` ([BUDGET], Section 3):

`effects/v1:steps`
: The number of times that the runner evaluates `start` or `resume`, in the run and in every run
  that it starts in order to answer it (Section 9.3).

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

## 8. Processing by the Runner

A runner is in the trusted base of every run it answers. This section states what it checks.

### 8.1. Before a Run

A runner that receives a run MUST NOT perform any of its requests unless:

1. the run's envelope is signed, and `signed/v1` required, as Section 5.1 requires;
2. `program` is the content hash of a complete construction of an effects goal or a program goal
   (Section 3), which the runner holds, and which a checker that the runner trusts has accepted
   ([EFFECTS], Section 6);
3. the grant is well-formed (Section 4), and covers the program's goal; and
4. the input is data.

Otherwise it responds with a failure (Section 10), and does not start the run.

### 8.2. At Each Step

A runner evaluates `start`, and then `resume`, as the host binding specifies. Before it performs
a request `requested(use, operation, args)`, it MUST check that:

1. `use` is the index of a use of the program's goal, or, for a program goal, `signature` is the
   signature of one of its uses, and `operation` one of that use's operations;
2. the grant permits `operation` for the use's signature;
3. `args` matches the operation's `args` rule;
4. the budget allows it (Section 7); and
5. if the operation is not `safe`, check 2 of Section 8.1 still holds: a checker that the runner
   trusts now accepts the program.

It then performs the request: an operation of the federation signature as Section 9 specifies,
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

### 8.3. Stopping

A runner stops a run, appends `stopped` with the reason, and answers with an outcome whose `end`
is that reason, if:

- a check of Section 8.2 fails: with `effects/v1:denied` for checks 1 and 2, `effects/v1:ill_formed`
  for check 3 or for a response that does not match its rule, `budget/v1:exhausted` for check 4,
  and `effects/v1:revoked` for check 5;
- the deadline of the run passes: with `deadline/v1:expired` [DEADLINE];
- the host's evaluation of a step fails, for example because it exceeds the runner's bounds on
  memory: with `refused`; or
- the principal, or the runner's own policy, ends it: with `refused`.

A runner SHOULD NOT stop a run between performing a request and appending its `answered` entry.

## 9. The Federation Signature

The **federation signature** is the effect signature whose `cddl` is the empty string and whose
`operations` are those of this section. Its arguments and responses are rules of
`effects-v1.cddl`. Its content hash is fixed by its encoding, and identifies it in uses and grants
like any other.

A runner performs its operations as a requester of this protocol, sending each call that one makes
to the executor of the permission that permits it (Section 4). They are the operations
that a planner needs: to ask a node for a candidate, to have a goal solved and checked, and to run
a program under part of its own grant. A program that uses them is a planner, and a planner can run
planners (Section 9.3).

```cddl
limited = { "goal": goal, ? "limits": spent }
```

Each operation that sends a call takes `limits`, a budget for that call. The runner sends the call
with `budget/v1`, each of whose limits is the lesser of the one that `limits` gives and the run's
remaining amount of that unit; with no `limits`, the call's limits are the run's remaining amounts
([BUDGET], Section 5.1). The call's consumption counts towards the run's.

### 9.1. propose

```cddl
propose-args = limited
propose-response = construction / failure
```

`propose` has the safety `safe`, and may consume every unit. The runner sends `solve` for `goal`
to the permission's executor, such as a model or another runner, and responds with the result. The
response is not checked: it may be partial, and need not satisfy its goal. The runner discards it,
and responds with a failure with the reason `unsolved`, only as [CORE], Section 6.3, requires.

### 9.2. delegate

```cddl
delegate-args = limited
delegate-response = construction / failure
```

`delegate` has the safety `safe`, and may consume every unit. The runner obtains a complete
construction for `goal`, by any means: from its own store, by `reuse/v1`, or by sending `solve` to
the permission's executor and solving the holes of what it receives. It responds with the construction only if a checker
that it trusts accepts it. Otherwise it responds with a failure.

Note: `propose` is a model's word, and `delegate` is the runner's check. A planner proposes a
sketch, delegates each of its holes, and halts with the composition, which its own goal can
require to satisfy the goal it was given.

### 9.3. run

```cddl
run-args = {
  "program": hash,
  "input": any,
  "grant": grant,
  ? "limits": spent,
}
run-response = outcome / failure
```

`run` has the safety `unsafe`, and may consume every unit. The runner sends `effects/v1:run` for the
program, the input and the grant to the permission's executor, on behalf of the run's principal and
with the budget of Section 9, and responds with the outcome. Where the executor is the runner's own
key, the runner runs the program itself, as it would answer that call. It MUST respond with a failure
with the reason `effects/v1:denied`, and not run the program, if the grant does not attenuate the
run's own grant.

A run that `run` starts is a **child** of the run that requested it. The child's transcript is
separate, and the parent's `answered` entry carries the child's outcome, which commits to the
child's transcript head. The child's consumption counts towards the parent's.

Note: This is the reflective tower [TOWER]: a program reifies a request, the runner above it decides
whether to perform it, and reflects the response back. A child has at most its parent's grant and
remaining budget, so authority and budget only shrink down the tower, and a principal can audit the
whole of it from the root outcome, by replaying each transcript in turn.

### 9.4. remaining

```cddl
remaining-args = {}
remaining-response = spent
```

`remaining` has the safety `safe`, and consumes only `effects/v1:requests`. The runner responds
with the run's remaining amount of each unit of its budget, whatever the permission's executor.

## 10. Failure Reasons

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
: The runner no longer accepts the program: no checker that it now trusts accepts it.

`effects/v1:ill_formed`
: A request's arguments, or a response, do not match the operation's rule.

A runner answers a run that fails a check of Section 8.1 with a failure: `effects/v1:rejected` for
check 2, `effects/v1:denied` for check 3, and `refused` otherwise. Once a run has started, the
runner answers with an outcome, never a failure.

## 11. Open Issues

Note: This section lists what the draft leaves open, for discussion before it is revised.

- **Host bindings.** `lean4` defines program goals ([LEAN4], Section 10), and the effects goals
  of [EFFECTS] are to be removed. A `verus` binding would make a Verus `fn` with a contract over
  the trace a program.
- **Long runs.** A run is answered once. `jobs/v1` applies only to `solve` ([JOBS], Section 2); it
  could apply to runs, with the transcript head as the job's head.
- **Transcript calls.** Calls for an entry with its inclusion proof, and for a consistency proof
  between two heads, carrying the proofs that Section 6.1 names.
- **Capabilities.** A grant names an executor and opaque capability bytes. An established format
  for attenuable capabilities could replace them.
- **Effect models.** A signature states only shapes, so proofs hold for every response of the right
  shape. A signature could carry a host-language model that constrains responses, such as that a
  `read` returns what the last `write` wrote, which the executor is then trusted to honor.
- **Concurrency.** A machine makes one request at a time. Concurrent requests need a richer action,
  and a rule for their order in the transcript.
- **Termination.** No program is required to halt, and runs are bounded only by `effects/v1:steps`
  and the deadline.
- **Vectors.** `vectors/effects-v1.json` has runs, outcomes, transcript entries and heads. Replay
  and the federation signature have none yet.

## 12. Security Considerations

**The trusted base of a run.** A run relies on the host's checker, which accepted the program; on
the host's evaluation, which must compute what the checker reasoned about; on the runner, which
checks every request; and on the executor of each operation, which acts in the world. The author of
the program, and the nodes that proposed and solved it, are not trusted. Replay (Section 6.2) lets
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
forwarded (Section 5.1).

**Revocation.** If a runner stops accepting a program during a run, for example because it no
longer trusts the checker that accepted it, the run stops at its next request that is not safe
(Section 8.2, check 5). Requests already performed are not undone.

**Resource exhaustion.** A program may request as much as its budget allows. A runner SHOULD
require a budget that limits `effects/v1:steps`, and bound the memory and time of each step.

**Disclosure.** An outcome, and a transcript, disclose the run's input, requests and responses to
any party to which they are shown.

## 13. References

### 13.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[BUDGET]
: "Cronch Federation Protocol: Budgets", version 1, `spec/budget-v1.md`.

[DEADLINE]
: "Cronch Federation Protocol: Deadlines", version 1, `spec/deadline-v1.md`.

[EFFECTS]
: "Cronch Federation Protocol: Effects", version 1, `spec/languages/effects.md`.

[EXECUTION]
: "Cronch Federation Protocol: Execution of Effects", version 1, `spec/execution-v1.md`.

[LEAN4]
: "Cronch Federation Protocol: Lean 4", `spec/languages/lean4.md`.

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

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

[RFC9162]
: Laurie, B., Messeri, E., and R. Stradling, "Certificate Transparency Version 2.0", RFC 9162,
  December 2021, <https://www.rfc-editor.org/info/rfc9162>.

### 13.2. Informative References

[JOBS]
: "Cronch Federation Protocol: Jobs", version 1, `spec/jobs-v1.md`.

[TOWER]
: Smith, B., "Reflection and Semantics in Lisp", POPL 1984, <https://doi.org/10.1145/800017.800513>.
