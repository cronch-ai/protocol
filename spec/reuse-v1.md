# Cronch Federation Protocol: Reuse of Equivalent Goals (`reuse/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `reuse/v1`, an extension to the core of the Cronch federation protocol by
which a node finds constructions for goals that are equivalent to its own, but not identical. Each
language may define an **identity hash** that equivalent goals share: the content hash of a single
goal to which its normalization procedure maps them, or the hash of a key that its identity
function computes from each. A requester
asks another node, by identity hash, for the constructions it knows, and checks any that it uses
against its own goal. A node also asks another for the check receipts it knows of one checker on
one construction against one goal, so that it can trust them in place of running the checker.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

The content hash of a goal commits to every byte of the goal ([CORE], Section 3.1). Goals that
differ only in a way that their language considers immaterial, such as the names of bound
variables, have different content hashes, so a node that has a construction for one cannot be
found by a node that asks about the other. This extension provides a second identifier for goals,
the identity hash, under which such goals coincide, and a call by which a node asks another for the
constructions it knows under that identifier.

A check receipt ([CORE], Section 4.5) is an object, and is named by a content hash that covers
its signatures. A node that knows a construction, a goal and a checker therefore cannot compute
the content hash of a check receipt of them, and cannot `fetch` it. This extension provides a
second call, by which a node asks another for the content hashes of the check receipts it knows
of them.

The normalization procedure or identity function of each language is defined by that language
([CORE], Section 7), and is outside the scope of this document.

`reuse-v1.cddl`, which accompanies this document, defines the structure of the extension's calls
and results in CDDL [RFC8610]. It is normative, together with the requirements in this document
that CDDL cannot express. It refers to the rule `hash` of `core.cddl`.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Normalization
: A language's procedure that maps a goal to a goal (Section 2.1).

Normal form
: The goal to which normalization maps a goal.

Identity function
: A language's procedure that maps a goal to its identity key (Section 2.2).

Identity key
: The bytes from which an identity function's identity hash is computed (Section 2.2).

Identity hash
: The identifier that equivalent goals share (Section 2).

Equivalent goals
: Goals that have the same identity hash.

## 2. Identity Hashes

A language family MAY specify how the identity hash of each of its goals is computed
([CORE], Section 7): by a normalization (Section 2.1), or by an identity function (Section 2.2),
but not both. The identity hash of a goal in a language that specifies neither is its content hash.

A language's normalization or identity function is specified by its family's documentation
([CORE], Section 7), and is not part of any object. An identity hash includes the goal's
`language` link, so goals in two languages never share one. A change to the function that
changes the identity hash of any goal is a new form of the identity key (Section 2.2), with its
own name.

A language SHOULD give two goals the same identity hash only if the language accepts the same
complete terms for both, and SHOULD give the same identity hash to as many such goals as is
practical.

Note: An identity hash shared by goals with different constructions causes lookups to return
constructions that fail to check (Section 6). It cannot cause an invalid construction to be
accepted.

### 2.1. Normalization

A language's normalization procedure MUST:

1. map each goal in the language to a goal in the same language;
2. be deterministic, so that every node maps a goal to the same normal form; and
3. map a normal form to itself.

The identity hash of a goal is then the content hash ([CORE], Section 3.1) of its normal form.

For example, in a language whose normalization renames bound variables in order of appearance,
`∀ a b : Nat, a + b = b + a` and `∀ x y : Nat, x + y = y + x` have different content hashes and
the same identity hash.

### 2.2. Identity Functions

A language's identity function maps each goal in the language to its **identity key**: the
encoding, in the profile of [CORE], Section 2, of an array whose first element is a text string
that the language definition chooses to name its identity function, whose second is the goal's
`language` link, and whose other elements the language definition specifies. It MUST be deterministic,
so that every node computes the same identity key for a goal.

The identity hash of a goal is then the SHA-256 digest [FIPS180-4] of its identity key, encoded as
a hash ([CORE], Section 3.2). An identity function MAY map a goal to no identity key, for example a
goal that its language cannot interpret, and the identity hash of such a goal is its content hash.

Note: An identity function suits a language whose equivalent goals are best recognized by a
structure that is not itself a goal, such as the type to which a checker elaborates a statement.
An identity key is an array and an object is a map, so an identity hash that an identity function
computes differs from every content hash, unless SHA-256 has a collision. Since the key contains
the goal's language, goals in different languages have different identity hashes, as
normalization keeps them apart by preserving the language.

## 3. Lookup

```cddl
lookup = {
  "type": "reuse/v1:lookup",
  "identity": hash,
}

matches = {
  "type": "reuse/v1:matches",
  "constructions": [* hash],
}
```

`reuse/v1:lookup` is a call ([CORE], Section 6.5). It requests the content hashes of the
constructions that the responder knows for goals whose identity hash is `identity`. It permits the
result `reuse/v1:matches`, and a failure.

`identity`
: An identity hash.

`constructions`
: The content hashes of constructions, each of which claims to satisfy a goal with the identity
  hash `identity`. The hashes MUST appear in strictly ascending bytewise order, and therefore
  without repetition. The list MAY be empty.

Both maps are closed: neither may contain any key that this section does not define. A receiver
that implements this extension MUST discard, without responding, a message whose payload or
result has a `type` qualified by `reuse/v1` and does not match `lookup`, `matches`, `receipts` or
`found` (Section 4), or whose `constructions` is not in strictly ascending order. A requester
MUST discard a response whose result is `matches` and that does not answer a `lookup` ([CORE],
Section 6.3).

This extension defines no data for `ext`. A message MUST NOT carry `reuse/v1` in `ext`, and a
receiver that implements this extension MUST ignore it there.

## 4. Check Receipts

```cddl
receipts = {
  "type": "reuse/v1:receipts",
  "construction": hash,
  "goal": hash,
  "checker": hash,
}

found = {
  "type": "reuse/v1:found",
  "receipts": [* hash],
}
```

`reuse/v1:receipts` is a call ([CORE], Section 6.5). It requests the content hashes of the
check receipts that the responder knows whose `construction`, `goal` and `checker` link to the
objects with the content hashes `construction`, `goal` and `checker`. It permits the result
`reuse/v1:found`, and a failure.

`receipts`
: The content hashes of check receipts. The hashes MUST appear in strictly ascending bytewise
  order, and therefore without repetition. The list MAY be empty. A check run ([CORE],
  Section 4.5) is listed as the check receipt it is read as, by its own content hash.

Both maps are closed. A receiver that implements this extension MUST discard, without responding,
a message whose `receipts` is not in strictly ascending order. A requester MUST discard a response
whose result is `found` and that does not answer a `receipts` call.

A responder SHOULD list only check receipts that it can supply in answer to `fetch`, and SHOULD
respond with an empty `receipts`, rather than a failure, if it knows none. A requester obtains
each listed check receipt with `fetch`, and trusts it only as [CORE], Section 4.5 permits: if its
signatures verify, and if it has chosen to trust its signer's check receipts for its checker.

Note: A check receipt listed in answer to `receipts` names the construction, goal and checker
that were asked for, or it is a check receipt of something else. A requester that fetches it
reads all three before it trusts it.

## 5. Processing by the Responder

A responder that implements this extension SHOULD index the constructions it holds by the identity
hash of the goal each claims to satisfy, computed with its own implementation of each language's
normalization or identity function. In answer to a lookup, it:

- SHOULD list only constructions that it can supply in answer to `fetch` ([CORE], Section 6.2);
- MAY list only some of the constructions it knows, for example the most recent, or those it has
  itself checked; and
- SHOULD respond with an empty `constructions`, rather than a failure, if it knows none.

A responder that answers `solve` MAY use its own index to find a construction for an equivalent
goal. Since its result must be a construction for the goal of the `solve` ([CORE], Section 6.3),
it responds with a construction whose `goal` is that goal's content hash, and whose term it
expects to satisfy that goal.

## 6. Processing by the Requester

A requester obtains each construction listed in `matches` with `fetch` ([CORE], Section 6.2),
from the responder or from any other node, and checks its content hash as that section requires.

A construction obtained through this extension claims to satisfy an equivalent goal, not
necessarily the requester's own. A requester:

- SHOULD obtain the goal that the construction's `goal` names, and confirm that its identity hash
  is the one looked up, before doing further work with the construction; and
- MUST check the construction's term against its own goal, with a checker of its own choosing,
  before relying on it as a construction for that goal ([CORE], Section 6.3).

The holes of such a construction are goals like any other, and may be the subject of further
calls.

## 7. Security Considerations

**Correctness is unaffected.** Every construction obtained through this extension is checked
against the requester's goal before it is relied on, so neither a faulty responder nor a
disagreement between implementations of an identity hash can cause an invalid construction to be
accepted. Either can cause a lookup to return constructions that fail to check.

**Disagreement.** Nodes that compute a goal's identity hash differently fail to find each other's
constructions. Each language definition that specifies a normalization or an identity function
SHOULD accompany it with test vectors of goals and their identity hashes.

**Resource exhaustion.** A responder may list many constructions, each of which a requester may
fetch and check. A requester may fetch as few as it chooses.

**Check receipts.** A responder may omit check receipts that it knows, for example a check
receipt whose result a requester would rather not see. A requester that needs every result of a
checker on a construction asks more than one node, or runs the checker itself.

**Disclosure.** An identity hash reveals as much about a goal as its content hash, and also
reveals which goals the requester considers equivalent to it: any node that holds a goal can
compute its identity hash and recognize lookups for it.

## 8. References

### 8.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.
