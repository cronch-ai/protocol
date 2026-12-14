# Cronch Federation Protocol: Inclusion Proofs

**Namespace:** `inclusion/v1`\
**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `inclusion/v1`, an extension to the core of the Cronch federation
protocol by which a node may request, and carry, a proof that an object is included in another
object: that the content hash of one object, the root, commits to a second object, the subject,
through a path of links. A proof consists of the objects on the path. It can be verified by any
node that holds the subject and knows the root's content hash.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 is finalized.

## 1. Introduction

### 1.1. Scope

The content hash of an object commits to every link in it ([CORE], Section 3.1). An object
therefore shows that each object it links to belongs to it, and a chain of objects shows the same
for an object at any depth of the Merkle directed acyclic graph that objects form.

The core defines no means of requesting or carrying such a chain. This document defines one, as
an extension in the sense of [CORE], Section 5.2. It adds no payload type and no call: a request
for a proof is carried by a `fetch` call, and a proof by a message that carries the subject.

The extension is identified by the namespace `inclusion/v1`. Its data, in the `ext` field of an
envelope, is a single data item in the encoding profile of [CORE], Section 2, whose
structure is defined in CDDL [RFC8610] in `inclusion-v1.cddl`. That file is normative, together with
the requirements in this document that CDDL cannot express. It refers to rules defined in
`core.cddl`.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Path
: A sequence of objects, each of which links to the next ([CORE], Section 4).

Root
: The first object on a path.

Subject
: The last object on a path: the object whose inclusion in the root a proof shows.

Proof
: The objects on a path other than the subject (Section 3.1).

## 2. Overview

Note: A requester that holds the content hash R of an object, and wants an object with content
hash S together with evidence that R refers to it, sends `fetch` for S with an `inclusion/v1`
request naming R (Section 4). The responder returns the object S, and attaches to its response
the objects on a path from R to S. The requester computes the content hash of S, and then, from
the subject towards the root, checks that each object links to the next and computes its content
hash. The content hash of the first object must be R.

For example, a proof that a goal H is a hole of a construction C consists of C alone. A proof
that a definition D is linked from the spec of a hole H of a construction C consists of C and H.

```mermaid
flowchart LR
  C["construction C<br/>(root R)"] -->|term| H["goal H"]
  H -->|spec| D["D<br/>(subject)"]
```

The verifier computes the content hash of D and finds a link to it in H, computes the content
hash of H and finds a link to it in C, and checks that the content hash of C is R.

A proof may also be carried without a request: for example, by a `solve` call whose goal is a
hole of a construction, to show to the responder which construction the goal belongs to
(Section 5).

## 3. Proofs

### 3.1. Structure

```cddl
inclusion-proof = {
  "type": "inclusion_proof",
  "path": [* bytes .cbor object],
}
```

`path`
: The encodings of the objects on the path, starting with the root, and without the subject. A
  proof whose `path` is empty shows that the subject is the root.

Each item of `path` MUST be the encoding of an object that conforms to [CORE].

Note: The content hash of each object is the SHA-256 digest of its item's bytes. Each object is
carried as its encoding, rather than as a nested item, so that an object nested as deeply as
[CORE], Section 2, permits can be carried in a proof.

### 3.2. Verification

The inputs to verification are a proof P, which conforms to Section 3.1; a subject S, which is an
object that conforms to [CORE]; and optionally an expected root, a content hash R. A verifier
MUST perform the following steps, and MUST treat the proof as invalid if any step fails.

1. Let n be the number of objects in the `path` of P. For each i from 0 to n - 1, let O(i) be
   the i-th object, counting from 0. Let O(n) be S.
2. For each i from 0 to n, let D(i) be the content hash of O(i).
3. For each i from 0 to n - 1, O(i) MUST contain a link to D(i + 1) ([CORE], Section 4).
4. The **root** of P for S is D(0). If an expected root R is given, D(0) MUST be equal to R.

If every step succeeds, the proof is valid, and shows that the object whose content hash is the
root of P for S refers to S through the path, each object on it linking to the next.

Note: A path is not unique. An object may link to another at more than one place, or through
more than one path, and a valid proof shows one of them. Where the position of the subject
matters to the verifier (for example, that it is a hole of the root, and not a definition its
term uses), the verifier examines the objects of the proof.

### 3.3. Construction of a Proof

Note: A node that holds every object on a path from a root to a subject constructs a proof by
listing, from the root, each object other than the subject.

## 4. Requests

### 4.1. Request

```cddl
inclusion-request = {
  "type": "inclusion_request",
  "root": hash,
}
```

A requester requests a proof by sending a `fetch` call ([CORE], Section 6.2) whose `hash` is the
content hash of the subject, and that carries `inclusion/v1` with the encoding of an
`inclusion-request` as its data.

`root`
: The content hash of the root.

A requester that would not use the subject without a proof SHOULD require `inclusion/v1` in the
call, so that a responder that does not implement this extension responds with the
failure reason `unsupported` ([CORE], Section 5.2) rather than with the subject alone.

### 4.2. Response

A responder that implements this extension, and responds to a `fetch` call that carries an
`inclusion-request` with the requested object as its result, MUST carry in the response, as
the data of `inclusion/v1`, the encoding of an `inclusion-proof` that is valid for that object
with the requested `root` as its expected root (Section 3.2). It MUST NOT respond with the object
without such a proof.

A responder that holds the requested object, but cannot construct a proof from the requested
root, SHOULD respond with the failure reason `inclusion/v1:no_proof`. A responder that does not
hold the requested object responds with `not_found`, as [CORE], Section 6.2, specifies.

A responder MAY respond with the failure reason `refused` to any request, for example one that
would require it to search for a path, or to disclose objects that it does not disclose
(Section 8).

Note: The `root` and the `hash` of a request may be equal. The proof is then empty.

### 4.3. Processing of the Response

A requester processes a response to a `fetch` call that carried an `inclusion-request` as
[CORE], Section 6.3, specifies, and then as follows, if the result is an object:

- If the response carries `inclusion/v1`, the requester MUST verify its data as a
  proof for the result, with the requested `root` as the expected root (Section 3.2). It MUST
  discard the response if the data is not the encoding of an `inclusion-proof`, or if the proof
  is invalid.
- If the response does not carry `inclusion/v1`, the responder does not implement this
  extension. The requester MAY use the object, as [CORE] permits, but MUST NOT treat it as
  included in the root on the basis of the response.

### 4.4. Failure

This document defines the following failure reason ([CORE], Section 5.3):

`inclusion/v1:no_proof`
: The responder holds the requested object, but cannot construct a proof of its inclusion in the
  requested root. The failure has no `detail`.

## 5. Proofs Carried by Other Messages

The **subject** of a message is:

- for a `solve` call, its goal;
- for a response whose result is an object, that object; and
- for a message whose payload is an object, that object.

No other message has a subject.

A sender MAY carry `inclusion/v1` in any message that has a subject, with the encoding of an
`inclusion-proof` for that subject as its data. A receiver that implements this extension MUST
verify the proof (Section 3.2), with the expected root given by Section 4.3 if the message is a
response to a request that carried an `inclusion-request`, and with no expected root otherwise. A
valid proof shows that the subject is included in the root of the proof for the subject. The
receiver decides whether that root is of consequence to it.

Note: For example, a node that delegates a hole of a construction it holds may attach to the
`solve` call a proof whose only object is the construction. The
responder then knows the content hash of the construction to which the goal belongs.

## 6. Message Processing

A receiver that implements this extension processes a message as [CORE], Section 8, specifies.
If the message carries `inclusion/v1`, then, before it processes the payload, the
receiver MUST discard the message, without responding, if:

- the message is a `fetch` call, and the data is not the encoding, in the profile of [CORE],
  Section 2, of an `inclusion-request` that conforms to this document;
- the message has a subject, and the data is not the encoding, in that profile, of an
  `inclusion-proof` that conforms to this document, or is a proof that is invalid for the
  subject (Section 3.2); or
- the message is neither a `fetch` call nor has a subject.

Note: A `fetch` call carries a request, and never a proof, since it has no subject. A response
whose result is `not_found` or a failure carries neither.

## 7. Conformance

An implementation conforms to this extension if it satisfies every requirement of this document,
and processes every test vector in `vectors/inclusion-v1.json` as that file specifies.

## 8. Security Considerations

**What a proof shows.** A valid proof shows only that the root's content hash commits to the
subject. It does not show that the root, the subject or any object on the path is correct, that
any construction on it has been checked, or that the root's content hash is of any consequence:
anyone can construct an object that refers to any other object, and a proof of its inclusion.
A proof is of use only to a verifier that has its own reason to rely on the root.

**No authentication.** A proof is not a statement by its sender. Anyone who holds the objects on
a path can construct the proof, and can relay it. A proof does not identify the sender, the
author of any object, or any party that has asserted the inclusion; authentication is provided
by the `signed/v1` extension.

**Collision resistance.** The soundness of a proof rests on the collision resistance of SHA-256.
A party able to find two objects with the same digest could prove the inclusion of an object that
the root does not refer to.

**Disclosure.** A proof discloses every object on the path in full. A responder SHOULD NOT
construct a proof that discloses an object that it would not disclose otherwise. A request
discloses to the responder that the requester knows the content hashes of the root and of the
subject.

**Resource exhaustion.** The cost of verification is linear in the size of the proof. A receiver
MAY discard a message whose proof is longer than it is willing to verify. A responder may have to
search the objects it holds for a path from the root to the subject, and MAY refuse a request
that would require it.

**Size.** A proof is as large as the objects on its path. A language that has large parts can
put each in an object of its own, linked from the rest, so that a path through it is short.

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
