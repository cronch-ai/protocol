# Cronch Federation Protocol: Deadlines (`deadline/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `deadline/v1`, an extension to the core of the Cronch federation protocol
by which a requester states the time within which it needs a response to a call. A deadline is
expressed as a duration relative to the transmission of the call, so that nodes need not share a
clock. It is advisory unless the requester marks it critical, in which case the responder is
bound to cease work on the call when the deadline elapses.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

The core of the protocol has no notion of time ([CORE], Section 6.4): a requester may cease
waiting for a response at any time, and a responder may send its response at any time. This
extension allows a requester to inform a responder of the time beyond which a response is of no
use to it, so that the responder may plan its work, cease work that can no longer be used, and
delegate subproblems with deadlines of their own.

`deadline-v1.cddl`, which accompanies this document, defines the structure of the extension's data
in CDDL [RFC8610]. It is normative, together with the requirements in this document that CDDL
cannot express.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Timeout
: The duration, in milliseconds, that a call's `deadline/v1` data states.

Deadline
: For the requester, the instant at which the timeout has elapsed since it sent the call. For the
  responder, the instant at which the timeout has elapsed since it received the call.

## 2. Extension Data

```cddl
deadline = {
  "timeout_ms": timeout,
}

timeout = uint .ge 1
```

The data of the extension is the byte string under the key `deadline/v1` in an envelope's `ext`
([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE], Section 2,
and MUST match the rule `deadline` of `deadline-v1.cddl`.

`timeout_ms`
: The timeout, in milliseconds. It MUST NOT be zero.

The map is closed, as are the maps of the core ([CORE], Section 2.3): it MUST NOT contain any key
other than `timeout_ms`.

A receiver that implements this extension MUST discard, without responding, a message whose
`deadline/v1` data violates the encoding profile or does not match `deadline-v1.cddl`. It MUST
NOT attempt to repair the data, nor treat the message as if it carried no deadline.

Note: A duration is used rather than an absolute time, such as a count of seconds since the Unix
epoch, so that no requirement of this extension depends on the agreement of clocks at different
nodes. Milliseconds allow deadlines shorter than a second, which interactive use requires, and an
unsigned integer of 64 bits represents durations far longer than any call requires.

## 3. Applicability

This extension applies only to calls. A sender MUST NOT include `deadline/v1` in an envelope whose
payload is a response or an unsolicited object. A receiver that implements this extension MUST
ignore `deadline/v1` in such an envelope, after checking its data as Section 2 requires.

## 4. Measurement of Time

Each node measures the timeout with its own clock, from the instant at which it sent the call
(for the requester) or received it (for the responder). The clock SHOULD be monotonic, and SHOULD
NOT be adjusted while a deadline is pending. No node is required to share a clock, or the time of
day, with any other.

The responder's deadline is later than the requester's by the time the call took to reach the
responder. A requester SHOULD choose a timeout that allows for this delay, and for the time a
response takes to return.

A responder that receives the same call more than once, as identified by its request hash
([CORE], Section 6), SHOULD measure the timeout from the first receipt.

## 5. Processing by the Responder

### 5.1. Advisory Deadlines

When `deadline/v1` is not listed in the call's `critical`, the deadline is advisory. A responder
that implements this extension:

- SHOULD NOT begin work on the call after its deadline has elapsed;
- SHOULD cease work on the call when its deadline elapses; and
- SHOULD, once its deadline has elapsed, respond promptly with the best result it then has: a
  construction, complete or partial, if it has one, and otherwise a failure with the reason
  `deadline/v1:expired` (Section 6).

A responder MAY refuse a call, with the reason `refused`, whose timeout it judges too short.

### 5.2. Critical Deadlines

When `deadline/v1` is listed in the call's `critical`, the deadline is binding on a responder that
implements this extension. In addition to the requirements of Section 5.1, the responder:

- MUST NOT begin work on the call after its deadline has elapsed;
- MUST cease work on the call when its deadline elapses; and
- if it responds after its deadline has elapsed, MUST respond with a result that it had obtained
  before the deadline elapsed, or with a failure with the reason `deadline/v1:expired`.

A responder that does not implement this extension responds to such a call with the reason
`unsupported` ([CORE], Section 5.2), and does not otherwise act on it.

Note: A requester marks a deadline critical when work performed after the deadline is a cost to
it, for example when work is billed. Whether the deadline is critical or not, the requester can
disregard a late response; marking it critical constrains the work that the responder performs.

### 5.3. Delegation

A responder that sends calls of its own in order to answer a call with a deadline, for example to
request constructions for the holes of a partial construction, SHOULD include `deadline/v1` in
each such call, with a timeout no longer than the time that remains before its own deadline, less
an allowance for the transmission of responses and for its own work. If the call it answers marks
`deadline/v1` critical, it SHOULD mark `deadline/v1` critical in each such call.

## 6. Failure Reason

This extension defines one failure reason ([CORE], Section 5.3):

`deadline/v1:expired`
: The responder's deadline elapsed before it obtained a construction to offer.

A failure with this reason MAY carry a `detail`, which, if present, MUST be UTF-8 text [RFC3629]
intended for people. It has no meaning defined by this document, and a receiver MUST NOT act on
its content.

A receiver that does not implement this extension treats the reason as `unsolved` ([CORE],
Section 5.3).

## 7. Processing by the Requester

A requester MAY cease waiting for a response once its deadline has elapsed. It MAY nonetheless
accept a response that arrives afterwards, subject to [CORE], Section 6.3: a response is not
invalid because it is late.

A requester MUST NOT rely on a responder's observance of a deadline, which it cannot verify.

## 8. Security Considerations

**Unverifiable observance.** A requester cannot determine whether a responder ceased work at its
deadline, or began work at all. A critical deadline is an obligation on conforming responders, not
a mechanism of enforcement.

**Resource exhaustion.** A deadline bounds the time, but not the other resources, that a call may
consume. `budget/v1` bounds cost. A responder may refuse any call, including one whose timeout is
longer than it is willing to serve.

**Replay.** Because a deadline is relative, a call that is retransmitted or replayed is given a
fresh deadline by each node that receives it for the first time. A responder that measures from
the first receipt of a request hash (Section 4) is not affected by retransmission. Unless the call
is signed (`signed/v1`), any party that observes a call may also alter or remove its deadline.

**Disclosure.** A timeout may reveal information about the requester's own deadlines, for example
those of the call it is itself answering.

## 9. References

### 9.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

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
