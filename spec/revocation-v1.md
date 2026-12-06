# Cronch Federation Protocol: Revocation (`revocation/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `revocation/v1`, an extension to the core of the Cronch federation
protocol by which a party declares that an object must no longer be relied on, and by which nodes
publish, verify and honor such declarations. A **revocation** names an object by its content hash,
gives a reason, and is signed by its **issuer**. Revocations are appended to **logs**: append-only
Merkle trees, as in Certificate Transparency [RFC9162], whose state is published as signed
**checkpoints** [TLOG-CHECKPOINT]. An object is **tainted** if it, or any object it refers to,
directly or through other objects, is revoked in a log that a node honors. A node does not answer a
`solve` with a tainted construction, and can show any requester the revocation that taints an
object, with a proof that the revocation is in the log.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

The core lets a requester check every construction it receives ([CORE], Section 6.3), so a
requester never relies on a responder's word that a construction is valid. Validity is not the
only reason to stop relying on an object, however. A construction may have been accepted through
a defect in a checker, a definition may describe a capability that its implementation does not
have, or a program may behave in a way that its author, or the party that relied on it, judges
harmful. None of these is visible in the object, and the core gives no way to say so.

This extension provides one, with the following properties:

- **Monotone.** A revocation is never withdrawn. The set of revoked content hashes only grows,
  so revocations from any number of logs combine by union, in any order, without coordination.
- **Upward-closed.** The content hash of an object commits to every object it refers to
  ([CORE], Section 3.1). A revocation therefore taints every object whose reference closure
  includes the revoked object (Section 4), and a node can decide taint from content hashes alone.
- **Tamper-evident.** A log is a Merkle tree of the revocations appended to it. Its operator
  signs each state of the tree, and anyone can verify that a revocation is in the log, and that a
  later state of the log extends an earlier one unchanged ([RFC9162], Section 2.1). A log cannot
  show different histories to different nodes without being detected by a node or witness that
  compares the checkpoints it has seen.

The extension does not decide which issuers may revoke, which logs a node honors, or what reasons
justify a revocation. Those are a node's policy (Section 7).

`revocation-v1.cddl`, which accompanies this document, defines the structure of the extension's
data, calls and results in CDDL [RFC8610]. It is normative, together with the requirements in this
document that CDDL cannot express. It refers to the rules `hash`, `failure` and `extension-name` of
`core.cddl`, and the rules `public-key` and `signature` of `signed-v1.cddl`.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Revocation
: A signed statement that the object with a given content hash must no longer be relied on
  (Section 3).

Issuer
: The holder of the Ed25519 key that signed a revocation, identified by that key.

Log
: An append-only sequence of revocations, together with the Merkle tree over them (Section 5).

Entry
: A revocation in a log, at a position, its **index**, counting from 0.

Checkpoint
: A signed statement by a log's operator of the log's size and the root hash of its Merkle tree
  at that size (Section 5.3).

Honored log
: A log whose entries a node applies (Section 7).

Revoked
: Of a content hash, with respect to a set of logs: an entry of one of the logs, at or below the
  size of a checkpoint under consideration, names it.

Reference closure
: Of an object: the object, and every object reachable from it through reference fields (Section
  4).

Tainted
: Of an object, with respect to a set of logs: the content hash of some object in its reference
  closure is revoked.

## 2. Overview

Note: An issuer signs a revocation of a content hash and submits it to the operator of a log. The
operator appends it, and publishes a new checkpoint. A node that honors the log reads its entries
(Section 6.2), verifies each, and adds each revoked content hash to its revoked set. From then on,
the node does not answer a `solve` with a construction whose reference closure contains a revoked
object, and when it answers a `fetch` of such an object, it attaches the revocation, with a proof
of its inclusion in the log (Section 6.5). A requester that honors the same log can verify the
proof against a checkpoint it has; one that does not can decide for itself whether to rely on the
object.

Every response from a node that implements this extension may carry the checkpoints against which
it was prepared (Section 6.5). A requester that later obtains a newer checkpoint of the same log
can ask for a consistency proof (Section 6.4), and learn whether anything revoked since affects
what it received.

## 3. Revocations

### 3.1. Structure

```cddl
revocation = {
  "type": "revocation",
  "revoked": hash,
  "reason": tstr .size (1..1024),
  ? "grounds": grounds,
  "issuer": public-key,
  "signature": signature,
}

grounds = {
  "name": extension-name,
  "evidence": [+ hash],
}
```

`revoked`
: The content hash of the object revoked. It may be the content hash of any object: a goal, a
  definition or a construction, complete or partial.

`reason`
: A statement of why the object is revoked, in UTF-8 [RFC3629], for people. It has no meaning to
  the protocol.

`grounds`
: Optional. A claim that the revocation can be checked, rather than taken on the issuer's word
  (Section 3.4): `name` names the kind of claim, and `evidence` lists the content hashes of the
  objects that demonstrate it.

`issuer`
: The issuer's Ed25519 public key, in the encoding of [RFC8032], Section 5.1.5, as in [SIGNED].

`signature`
: The Ed25519 signature ([RFC8032], Section 5.1.6) of the signed bytes of the revocation (Section
  3.2) under `issuer`.

The map is closed: it MUST NOT contain any key other than those above. A revocation is encoded in
the profile of [CORE], Section 2.

Note: A revocation carries no time. Its position in a log orders it, and the log's checkpoints
date it as precisely as a node needs: a revocation is in effect for a node from the first
checkpoint of an honored log that includes it.

### 3.2. Signed Bytes

Let R be the revocation without `signature`. The **signed bytes** of the revocation are the
concatenation of:

1. the 21-byte domain-separation prefix consisting of the ASCII [RFC20] characters
   `cronch/revocation/v1` followed by one byte of value zero (in hexadecimal,
   `63 72 6f 6e 63 68 2f 72 65 76 6f 63 61 74 69 6f 6e 2f 76 31 00`); and
2. the encoding of R in the profile of [CORE], Section 2.

Note: The prefix differs from that of [SIGNED], so a signature on a revocation cannot be taken
for a signature on a message, or the reverse, even if the issuer uses the same key for both.

### 3.3. Verification

A node MUST treat a revocation as **valid** if, and only if, it matches the rule `revocation`, is
encoded in the profile of [CORE], Section 2, and its `signature` verifies under `issuer` over its
signed bytes, with the verification of [RFC8032], Section 5.1.7, in the strict form that
[SIGNED], Section 5, requires. A node MUST ignore an entry that is not a valid revocation, but it
MUST NOT treat the log as invalid for that reason alone: the entry is part of the log's Merkle
tree, and proofs over the tree remain valid (Section 5).

### 3.4. Grounds

Most reasons to revoke an object are judgments that only the issuer can vouch for: a key was
compromised, a checker has a defect that no one has yet exploited, or a program does harm. Some
can be demonstrated with objects, so that a node can confirm the revocation itself. `grounds`
carries such a demonstration.

`name` is an extension name ([CORE], Section 5.2), qualified by the namespace of the extension that
defines it. Its definition MUST say which objects `evidence` lists, and how a node checks, from
those objects, the revoked object and objects that the [CORE] calls retrieve, that the claim holds.
This document defines one name:

`revocation/v1:rejected`
: `evidence` is the content hash of a construction in the reference closure of the revoked
  object. The claim is that a checker for the `spec_lang` of the construction's goal rejects the
  construction ([CORE], Section 6.3). A node checks it by obtaining the construction, its goal and
  the objects it refers to, and checking the construction as [CORE], Section 6.3, requires.

`revocation/v1:contradiction`
: `evidence` is the content hash of a complete construction whose goal is a falsum goal of its
  language ([CORE], Section 7), and whose reference closure includes the revoked object. The claim
  is that a checker for that goal's `spec_lang` accepts the construction, so the definitions and
  axioms in its reference closure are inconsistent. A node checks it by obtaining the
  construction, its goal and the objects it refers to, and confirming that the goal is a falsum
  goal, that the revoked object is in the construction's reference closure, and that the
  construction satisfies its goal ([CORE], Section 6.3).

Note: The grounds hold for any object in the construction's closure, but an issuer SHOULD revoke
the narrowest one at fault (Section 7), usually the definition or axiom that the contradiction
needs. A construction of a goal and one of its negation can be composed into a construction of a
falsum goal, so such a pair needs no name of its own. If a node's checker rejects the
construction, the contradiction grounds do not hold, but `rejected` grounds with the same
evidence, against the construction, do.

Grounds do not affect whether a revocation is valid (Section 3.3), or what it taints (Section 4).
They inform a node's policy (Section 7): a node MAY honor a revocation whose grounds it has checked
and found to hold even if it does not otherwise honor the issuer, and MAY treat a revocation whose
grounds it has checked and found not to hold as if it were not a valid revocation. A node that does
not recognize `name`, or has not checked the grounds, treats the revocation as if it had none.

Note: A language document or another extension can define further names. A new name needs no
new version of this extension.

## 4. Taint

The **reference fields** of an object are the fields of its header that contain content hashes
([CORE], Section 3.1): `context` of a goal or a definition, and `goal`, `holes` and `deps` of a
construction. An object **refers** to each object whose content hash appears in one of its
reference fields. The **reference closure** of an object is the smallest set that contains the
object and, for each object it contains, every object that object refers to.

An object is **tainted**, with respect to a set of logs and a checkpoint of each, if the content
hash of any object in its reference closure is revoked by a valid revocation in an entry of one of
those logs whose index is less than the size of that log's checkpoint.

Note: Taint is decided from content hashes. A node need not hold every object in the reference
closure to find that an object is tainted: if it holds a revoked object's content hash in a
reference field of any object on a path to it, the path shows the taint, and [INCLUSION] can prove
the path to a third party.

Note: Taint flows only from an object to the objects that refer to it. A construction of a goal is
tainted if the goal is revoked, since the construction refers to its goal; but a goal is not
tainted by a revoked construction of it, since a goal refers to none of its constructions. A
requester that solves a goal again, after a construction of it is revoked, may receive a different
construction, which is not tainted.

Note: A content hash, once revoked, stays revoked. An object identical to a revoked object has the
same content hash, and is revoked too. An issuer that revoked an object in error cannot reinstate
it. A node that wants the object back must rely on a different object, or disregard the entry
(Section 7).

## 5. Logs

### 5.1. Merkle Tree

A log of n entries has a Merkle tree, whose leaves are, in order of index, the encodings of its
entries in the profile of [CORE], Section 2. Its **root hash** is the Merkle Tree Hash of the
list of those encodings, as defined in [RFC9162], Section 2.1.1, with SHA-256 [FIPS180-4] as
the hash algorithm: the hash of a leaf `d` is `SHA-256(0x00 || d)`, and the hash of an interior
node with children `l` and `r` is `SHA-256(0x01 || l || r)`. The root hash of an empty log is the
SHA-256 digest of the empty string.

A log MUST only be appended to. Once a checkpoint of size n has been published, the first n
entries of the log MUST NOT change.

### 5.2. Proofs

An **inclusion proof** shows that an entry is at an index in a log of a given size, against that
size's root hash. A **consistency proof** shows that the log of one size is a prefix of the log of
a larger size, against both root hashes. Both are lists of SHA-256 digests, as defined in
[RFC9162], Sections 2.1.3.1 and 2.1.4.1, and a node MUST verify them with the algorithms of
[RFC9162], Sections 2.1.3.2 and 2.1.4.2.

[RFC9162] defines a consistency proof only from a size greater than zero to a larger size. This
document also defines one between equal sizes, and one from size zero, and both are empty. Between
equal sizes, the proof verifies if, and only if, the two root hashes are equal; from size zero, if,
and only if, the first root hash is that of an empty log.

```cddl
proof = [* digest]
digest = bstr .size 32
```

### 5.3. Checkpoints

A **checkpoint** is a signed note [SIGNED-NOTE] whose text is a checkpoint as defined by
[TLOG-CHECKPOINT]: the log's **origin**, its size as an ASCII decimal integer, and its root hash
in standard base64 [RFC4648], each on its own line, followed by no extension lines. The note is
signed by the log's operator with at least one Ed25519 signature, as [SIGNED-NOTE] defines for
Ed25519 keys, whose key name is the origin.

The origin of a log MUST be unique to it, and SHOULD be an `https` URL without its scheme, as
[TLOG-CHECKPOINT] recommends, for example `node.example.org/revocations`. A log is identified by
its origin and its operator's Ed25519 public key.

A node MUST treat a checkpoint as valid for a log if, and only if, it is a well-formed signed note
whose text is a well-formed checkpoint with the log's origin, and it carries a valid signature by
the log's key. A checkpoint MAY carry other signatures, such as witness cosignatures
[TLOG-COSIGNATURE]; a node ignores those it does not use.

```cddl
checkpoint = tstr
```

Note: The checkpoint is the C2SP format, unchanged, so that a revocation log can be monitored and
witnessed by tools and witness networks built for transparency logs, with no knowledge of this
protocol.

## 6. Calls and Results

A node that operates a log MUST answer the calls of Sections 6.1 to 6.4 for it. A node that only
honors logs need not answer them. Each call names its log by its origin. A node that operates no
log with that origin MUST answer the call with the failure reason `revocation/v1:unknown_log`,
with no detail.

Every call of this section is free of side effects, and its result depends only on the log, so a
requester MAY send it to any node that serves the log, and MAY retry it.

### 6.1. Checkpoint

```cddl
latest = {
  "type": "revocation/v1:latest",
  "log": tstr,
}

checkpoint-result = {
  "type": "revocation/v1:checkpoint",
  "checkpoint": checkpoint,
}
```

`revocation/v1:latest` asks for the log's latest checkpoint. The result is
`revocation/v1:checkpoint`, with a valid checkpoint of the log (Section 5.3). The node SHOULD
answer its most recent checkpoint.

### 6.2. Entries

```cddl
entries = {
  "type": "revocation/v1:entries",
  "log": tstr,
  "start": uint,
  "end": uint,
}

entries-result = {
  "type": "revocation/v1:entries",
  "entries": [* bstr],
}
```

`revocation/v1:entries` asks for the entries whose indices are at least `start` and less than
`end`, which MUST be greater than `start`. The result is `revocation/v1:entries`, whose `entries`
are the encodings of consecutive entries of the log, as they are leaves of its Merkle tree,
starting with the entry at index `start`. A node MAY return fewer entries than were asked for, but
at least one if the log has an entry at `start`. If the log has no entry at `start`, the node
MUST answer the call with the failure reason `revocation/v1:out_of_range`, with no detail.

Note: Each entry is carried as the bytes of its leaf, and not as a decoded revocation, so that a
requester can hash it as the tree does, and so that an entry that is not a valid revocation
(Section 3.3) is carried as it is.

### 6.3. Inclusion

```cddl
inclusion = {
  "type": "revocation/v1:inclusion",
  "log": tstr,
  "index": uint,
  "size": uint,
}

inclusion-result = {
  "type": "revocation/v1:inclusion",
  "entry": bstr,
  "proof": proof,
}
```

`revocation/v1:inclusion` asks for the entry at `index`, and its inclusion proof in the log of
size `size`, which MUST be greater than `index`. The result carries the entry's leaf and the
inclusion proof ([RFC9162], Section 2.1.3.1). If the node has not published a checkpoint of size
`size`, or `index` is not less than `size`, it MUST answer the call with the failure reason
`revocation/v1:out_of_range`, with no detail.

### 6.4. Consistency

```cddl
consistency = {
  "type": "revocation/v1:consistency",
  "log": tstr,
  "first": uint,
  "second": uint,
}

consistency-result = {
  "type": "revocation/v1:consistency",
  "proof": proof,
}
```

`revocation/v1:consistency` asks for the consistency proof between the log of size `first` and the
log of size `second` ([RFC9162], Section 2.1.4.1), where `first` MUST be at most `second`. If the
node has not published checkpoints of both sizes, or `first` is greater than `second`, it MUST
answer the call with the failure reason `revocation/v1:out_of_range`, with no detail.

### 6.5. Extension Data

```cddl
revocation-data = {
  ? "checkpoints": [+ checkpoint],
  ? "evidence": [+ evidence],
}

evidence = {
  "log": tstr,
  "index": uint,
  "size": uint,
  "entry": bstr,
  "proof": proof,
}
```

The data of the extension is the byte string under the key `revocation/v1` in an envelope's
`ext` ([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE],
Section 2, and MUST match the rule `revocation-data`. It is advisory: a node MUST NOT list
`revocation/v1` in `required`, and a receiver that does not implement this extension ignores it.

`checkpoints`
: In a response, the latest checkpoint of each log that the responder honored when it prepared
  the result, one for each log, in strictly ascending order of their encodings. The responder
  asserts that, as of these checkpoints, the result is not tainted, or, if it is, that `evidence`
  shows why.

`evidence`
: Revocations that taint the result: for each, the log and the index of its entry, a size of the
  log for which the responder includes a checkpoint in `checkpoints`, the entry's leaf, and its
  inclusion proof in the log of that size. Strictly ascending by the UTF-8 bytes of `log`, then
  by `index`, so that no revocation is listed twice.

A node that implements this extension, and honors at least one log, SHOULD attach `checkpoints` to
each response to a `solve` or a `fetch`.

## 7. Honoring Logs

Which logs a node honors is its policy. A node SHOULD publish the logs it honors, by origin and
key, so that requesters can decide whether its answers suit them.

A node that honors a log:

1. MUST obtain the log's checkpoints, and MUST verify that each checkpoint it accepts is
   consistent with the last it accepted of the same log, with a consistency proof (Section 6.4),
   before it relies on the entries the new checkpoint adds. A node that finds two checkpoints of
   the same log that are not consistent MUST stop honoring the log's later entries until its
   operator resolves the conflict by means outside this document, and SHOULD publish both
   checkpoints.
2. MUST verify each entry it applies: that it is a valid revocation (Section 3.3), and that it is
   in the log, either by obtaining every entry up to the checkpoint's size and recomputing the root
   hash, or by an inclusion proof (Section 5.2).
3. MUST NOT answer a `solve` with a construction that is tainted with respect to the logs it
   honors, as of the checkpoints it attaches to the response, or, if it attaches none, as of the
   latest checkpoints it has accepted.
4. MAY answer a `fetch` of a tainted object with the object, and if it does, MUST attach
   `evidence` for at least one revocation that taints it (Section 6.5).

A node MAY honor only some issuers of a log: for example, only revocations whose `issuer` its
policy lists for the log. Such a node treats the other entries as if they were not valid
revocations. An operator of a log SHOULD publish which issuers it accepts entries from, and SHOULD
append only valid revocations from them.

A node MAY also disregard particular entries of a log it honors, each identified by the log's
origin and the entry's index, and treats each as if it were not a valid revocation. A node that
does so SHOULD publish the entries it disregards with the logs it honors, so that requesters can
see where its view of taint differs from the logs'. This is how a node recovers from a revocation
it judges mistaken: the log stays append-only, and every other node's view is unchanged.

Note: An issuer cannot undo a revocation, since a log is append-only and a revocation carries no
time (Section 3.1). A mistaken revocation of a construction is cheap to recover from: its goal is
not tainted (Section 4), so a requester can solve the goal again and receive a construction with a
different content hash. A mistaken revocation of a goal or a definition is costly: every object
whose reference closure includes it is tainted, and an identical object is revoked too, so it must
be stated again with different bytes and everything built on it rebuilt, unless the nodes that
matter disregard the entry. An issuer SHOULD therefore revoke the narrowest object that suffices:
a construction rather than its goal, and a goal or definition only when the object itself, not a
construction of it, is at fault. Grounds (Section 3.4) let a node decide, without trusting the
issuer, whether to disregard an entry.

Note: Honoring logs combines by union. A node that honors two logs treats an object as tainted if
either log revokes any object in its reference closure, so adding a log can only taint more
objects, never fewer. Two nodes that negotiate what they will accept from each other can take the
union of the logs each honors, and need no agreement on order.

## 8. Message Processing

This extension adds the failure reasons `revocation/v1:unknown_log` and
`revocation/v1:out_of_range`, the calls of Sections 6.1 to 6.4 and their results, and the extension
data of Section 6.5. A receiver that does not implement it answers its calls as [CORE], Section
6.5, requires, and ignores its data.

A requester that receives a result that matches none of the rules of Section 6 for the call it
sent, or `evidence` whose inclusion proof does not verify against a checkpoint in the same
`checkpoints`, MUST treat the response as invalid ([CORE], Section 6.3).

## 9. Conformance

A node conforms to this extension as a **log** if it operates at least one log as Section 5
requires and answers the calls of Section 6 for it; and as an **honoring node** if it follows
Section 7. A node may be both.

The vectors in `vectors/revocation-v1.json` are the conformance suite: valid and invalid revocations,
their signed bytes, Merkle Tree Hashes, inclusion and consistency proofs, checkpoints, and taint
over reference closures.

## 10. Security Considerations

**Who may revoke.** A revocation is signed by its issuer, not by an authority the protocol names.
Anyone can sign one, and anyone who operates a log can append one. A revocation therefore has
effect only through a node's choice of logs, and of issuers within them (Section 7). A node that
honors a log whose operator appends revocations indiscriminately lets that operator withhold any
object from its answers, which is a denial of service, but never makes the node accept an object
it would otherwise reject.

**Split views.** A log operator could show different checkpoints to different nodes, for example
to hide a revocation from some of them. The consistency check of Section 7 detects a split view
between the checkpoints that one node sees. Detecting one between nodes requires them, or
witnesses [TLOG-COSIGNATURE], to compare checkpoints. A node SHOULD require witness
cosignatures on the checkpoints of a log it does not operate, once witnesses for it exist.

**Withholding.** A node can omit a log from its `checkpoints`, or attach an old checkpoint, and so
answer a construction that a newer entry taints. A requester that relies on revocations SHOULD
check the result itself against the latest checkpoints of the logs it honors, which needs only
the content hashes in the result's reference closure.

**Taint is not validity.** A tainted object may be perfectly valid, and an untainted one may not
be. A requester MUST check every construction as [CORE], Section 6.3, requires, whatever its
taint.

**Grounds are a claim.** A revocation's `grounds` is the issuer's claim, which its signature does
not make true. A node that relies on grounds to honor a revocation MUST check them itself. A check
of `revocation/v1:rejected` is as reliable as the checker that performs it: a checker that rejects
a construction through a defect of its own can make grounds appear to hold.

**Reasons are untrusted text.** A node that shows `reason` to a person SHOULD treat it as
untrusted input.

## 11. References

### 11.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[SIGNED]
: "Cronch Federation Protocol: Signed Messages", version 1, `spec/signed-v1.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[RFC20]
: Cerf, V., "ASCII format for network interchange", STD 80, RFC 20, October 1969,
  <https://www.rfc-editor.org/info/rfc20>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3629]
: Yergeau, F., "UTF-8, a transformation format of ISO 10646", STD 63, RFC 3629, November 2003,
  <https://www.rfc-editor.org/info/rfc3629>.

[RFC4648]
: Josefsson, S., "The Base16, Base32, and Base64 Data Encodings", RFC 4648, October 2006,
  <https://www.rfc-editor.org/info/rfc4648>.

[RFC8032]
: Josefsson, S. and I. Liusvaara, "Edwards-Curve Digital Signature Algorithm (EdDSA)", RFC 8032,
  January 2017, <https://www.rfc-editor.org/info/rfc8032>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

[RFC9162]
: Laurie, B., Messeri, E., and R. Stradling, "Certificate Transparency Version 2.0", RFC 9162,
  December 2021, <https://www.rfc-editor.org/info/rfc9162>.

[SIGNED-NOTE]
: C2SP, "Note", <https://c2sp.org/signed-note>.

[TLOG-CHECKPOINT]
: C2SP, "Transparency Log Checkpoints", <https://c2sp.org/tlog-checkpoint>.

### 11.2. Informative References

[INCLUSION]
: "Cronch Federation Protocol: Inclusion Proofs", version 1, `spec/inclusion-v1.md`.

[TLOG-COSIGNATURE]
: C2SP, "Transparency Log Witness Cosignatures", <https://c2sp.org/tlog-cosignature>.
