# Cronch Federation Protocol: Jobs (`jobs/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `jobs/v1`, an extension to the core of the Cronch federation protocol by
which a requester observes, collects and cancels work in progress on a `solve` call. A responder
that accepts the call as a **job** answers at once with an identifier for it, and keeps a
**head**: the content hash of its current best construction for the goal. The requester polls the
job for its head and state, fetches heads as ordinary objects, and may cancel the job.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

In the core, a `solve` call has a single response, which the responder sends when it has finished
([CORE], Section 6.1). A requester learns nothing of the responder's progress until then, cannot
use a partial construction that the responder has already found, and cannot ask the responder to
stop. This extension provides each of these, without connection or session state: a job is named
by an identifier, every exchange about it is an ordinary call, and every construction it produces
is an ordinary object.

`jobs-v1.cddl`, which accompanies this document, defines the structure of the extension's data,
calls and results in CDDL [RFC8610]. It is normative, together with the requirements in this
document that CDDL cannot express. It refers to the rules `hash` and `failure` of `core.cddl`.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Job
: Work by a responder on the goal of a `solve` call, which it answered with a job identifier
  (Section 3).

Job identifier
: The bytes, chosen by the responder, that name a job.

Head
: The content hash of the responder's current best construction for the job's goal (Section 5).

Running, Done
: The states of a job: work on it continues, or has ceased.

## 2. Extension Data

```cddl
jobs = {}
```

A requester that will accept a job in answer to a `solve` call includes `jobs/v1` in the call's
`ext`. The data MUST be a single data item encoded in the profile of [CORE], Section 2, and MUST
match the rule `jobs` of `jobs-v1.cddl`: an empty map.

This extension applies only to `solve` calls. A sender MUST NOT include `jobs/v1` in any other
envelope. A receiver that implements this extension MUST discard, without responding, a message
whose `jobs/v1` data violates the encoding profile or does not match `jobs-v1.cddl`, and MUST
ignore `jobs/v1` in an envelope whose payload is not a `solve`, after checking its data.

A requester SHOULD NOT require `jobs/v1`, since a responder that does not implement
this extension can answer the call as the core specifies.

## 3. Jobs

Note: A job, from the `solve` to its result:

```mermaid
sequenceDiagram
    autonumber
    participant R as Requester
    participant S as Responder
    R->>S: solve, carrying jobs/v1
    S-->>R: jobs/v1:job, with its id (Section 3)
    loop while the job runs
        R->>S: jobs/v1:poll (Section 4)
        S-->>R: jobs/v1:status, running, with the head h once it has one (Section 5)
        R->>S: fetch(h)
        S-->>R: the construction h, which R checks before relying on it
    end
    R->>S: jobs/v1:poll, or jobs/v1:cancel to stop the work
    S-->>R: jobs/v1:status, done, with a head or a failure
```

```cddl
job = {
  "type": "jobs/v1:job",
  "id": job-id,
}

job-id = bstr .size (16..64)
```

A responder that implements this extension, and receives a `solve` that carries `jobs/v1`, MAY
answer it at once with the result `jobs/v1:job`, which [CORE], Section 6.5, permits for such a
call. It then works on the goal as a job. It MAY instead answer the call as the core specifies.

`id`
: The job identifier: 16 to 64 bytes. A responder SHOULD use 16 or more bytes from a
  cryptographically secure random number generator, and SHOULD NOT use one identifier for two
  jobs.

The job's goal is the goal of the `solve`. Any `deadline/v1` or `budget/v1` that the `solve`
carries applies to the job, and a deadline is measured from the receipt of the `solve`.

A requester MUST discard a response whose result is `jobs/v1:job` and that does not answer a
`solve` that carries `jobs/v1`.

## 4. Calls

```cddl
poll = {
  "type": "jobs/v1:poll",
  "job": job-id,
}

cancel = {
  "type": "jobs/v1:cancel",
  "job": job-id,
}
```

`jobs/v1:poll` and `jobs/v1:cancel` are calls ([CORE], Section 6.5) about the job whose identifier
is `job`. Each permits the result `jobs/v1:status` (Section 5), and a failure.

`jobs/v1:poll`
: Requests the job's state and head.

`jobs/v1:cancel`
: Requests that the responder cease work on the job, and then requests its state and head, as
  `poll` does.

A requester sends them to the responder that answered the `solve` with the job.

A responder that has no job with the identifier `job`, for example because it has discarded it
(Section 6), responds with a failure with the reason `jobs/v1:unknown_job` ([CORE],
Section 5.3). A failure with this reason MUST NOT carry a `detail`. A receiver that does not
implement this extension treats the reason as `unsolved`.

## 5. Status

```cddl
status = running / finished / failed

running = {
  "type": "jobs/v1:status",
  "state": "running",
  ? "head": hash,
}

finished = {
  "type": "jobs/v1:status",
  "state": "done",
  "head": hash,
}

failed = {
  "type": "jobs/v1:status",
  "state": "done",
  "failure": failure,
}
```

`state`
: `running` if work on the job continues, and `done` if it has ceased, whether it was completed,
  cancelled, or ended by a deadline or a budget.

`head`
: The content hash of the responder's current best construction for the job's goal: complete or
  partial. A running job has a head once the responder has a construction to offer. A job that is
  done with a head has ceased, and its head is the result of the job.

`failure`
: The failure with which the job ended, as the core defines it ([CORE], Section 5.3), when it is
  done without a construction to offer. A failure's reasons have the meanings they have as the
  result of a `solve`; in particular, `jobs/v1:unknown_job` does not appear here.

A status is `running`, with or without a head, or `done`, with exactly one of a head and a
failure. A receiver that implements this extension MUST discard, without responding, a message
whose call or result has a `type` qualified by `jobs/v1` and does not match the rules of this
document. A requester MUST discard a response whose result is `jobs/v1:status` and that does not
answer a `poll` or a `cancel`.

A responder SHOULD update a job's head whenever it obtains a construction that it judges better
than the current head. Successive heads are not required to improve in any respect that the
requester can check: a later head may have more holes than an earlier one. A job's state, once
`done`, SHOULD NOT change, nor its head.

Each head is the content hash of a construction, which the requester obtains with `fetch` ([CORE],
Section 6.2). A responder SHOULD be able to supply each head that it has reported, for as long as
it retains the job. A requester MUST discard a head construction whose `goal` is not the content
hash of the job's goal, and MUST check any construction it accepts before relying on it ([CORE],
Section 6.3).

## 6. Processing by the Responder

A responder that implements this extension:

- SHOULD cease work on a job promptly when it is cancelled, and SHOULD then answer polls with the
  state `done`, with the best head it has, or with a failure;
- SHOULD retain a job, and the constructions of its heads, at least until the deadline of its
  `solve`, if the `solve` carries `deadline/v1`, and otherwise for a period of its choosing; and
- MAY discard a job that is done, and its heads, after a period of its choosing, and then answers
  calls about it with `jobs/v1:unknown_job`.

A responder MAY limit the number of jobs it runs for any requester, and MAY refuse a `poll` sent
more often than it is willing to answer.

### 6.1. Access

A job identifier is the only authority that this extension requires for `poll` and `cancel`: any
node that holds it may send them. A responder therefore SHOULD NOT disclose a job identifier to
any node other than the requester.

If the `solve` was signed with `signed/v1`, a responder SHOULD answer `poll` and `cancel` for the
job only if they are signed by the same key, and MAY restrict `fetch` of the job's heads in the
same way. A requester SHOULD sign a `solve` that carries `jobs/v1`, and the calls about its job,
when it relies on that restriction.

## 7. Processing by the Requester

A requester that receives a job:

- polls it, as often as it needs, to learn its state and head;
- MAY fetch and check any head while the job is running, and MAY rely on a construction that it
  has checked, whatever the job's later state;
- SHOULD cancel a job whose result it no longer needs; and
- SHOULD fetch the final head of a job that is done promptly, since the responder may discard it.

A requester MUST NOT rely on a responder's reports of progress, or on its observance of a cancel,
which it cannot verify.

## 8. Security Considerations

**Correctness is unaffected.** A head is a content hash, and the construction it names is fetched,
compared with its hash, and checked like any other. A responder that reports false heads causes
wasted work, but cannot cause an invalid construction to be accepted.

**Authority.** Possession of a job identifier allows any node to learn a job's progress and to
cancel it. An identifier that is guessable, or disclosed, gives that authority to others. Where
the `solve` is signed, Section 6.1 restricts it to the requester's key.

**Resource exhaustion.** A job holds resources at the responder until it is done and discarded.
Responders limit the jobs and polls they accept (Section 6), and `deadline/v1` and `budget/v1`
bound a job's work as they bound a `solve`'s.

**Disclosure.** A head reveals the responder's progress to any node that can fetch it, and a poll
reveals the requester's continued interest in the job.

## 9. References

### 9.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.
