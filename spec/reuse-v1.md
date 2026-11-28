# Cronch Federation Protocol: Reuse of Equivalent Goals (`reuse/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `reuse/v1`, an extension to the core of the Cronch federation protocol by
which a node finds constructions for goals that are equivalent to its own, but not identical. Each
language may define a normalization procedure, which maps equivalent goals to a single goal, and
the content hash of that goal is the **identity hash** of every goal it normalizes. A requester
asks another node, by identity hash, for the constructions it knows, and checks any that it uses
against its own goal.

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

The normalization procedure of each language is defined by that language ([CORE], Section 7), and
is outside the scope of this document.

`reuse-v1.cddl`, which accompanies this document, defines the structure of the extension's call
and result in CDDL [RFC8610]. It is normative, together with the requirements in this document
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
: A language's procedure that maps a goal to a goal (Section 2).

Normal form
: The goal to which normalization maps a goal.

Identity hash
: The content hash of a goal's normal form (Section 2).

Equivalent goals
: Goals that have the same identity hash.

## 2. Identity Hashes

The normalization procedure of a language, where its language definition specifies one ([CORE],
Section 7), MUST:

1. map each goal in the language to a goal with the same `spec_lang`;
2. be deterministic, so that every node maps a goal to the same normal form; and
3. map a normal form to itself.

The normalization of a language that does not specify one maps each goal to itself.

The **identity hash** of a goal is the content hash ([CORE], Section 3.1) of its normal form. The
identity hash of a goal in a language without normalization is therefore its content hash.

A language's normalization is part of its definition, and is identified by its `spec_lang`. A
change to it that changes the normal form of any goal requires a new `spec_lang`.

A language's normalization SHOULD map two goals to the same normal form only if the language
accepts the same complete terms for both, and SHOULD map to the same normal form as many such
goals as is practical.

Note: A normalization that maps goals with different constructions to one normal form causes
lookups to return constructions that fail to check (Section 5). It cannot cause an invalid
construction to be accepted.

For example, in a language whose normalization renames bound variables in order of appearance,
`∀ a b : Nat, a + b = b + a` and `∀ x y : Nat, x + y = y + x` have different content hashes and
the same identity hash.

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
result has a `type` qualified by `reuse/v1` and does not match `lookup` or `matches`, or whose
`constructions` is not in strictly ascending order. A requester MUST discard a response whose
result is `matches` and that does not answer a `lookup` ([CORE], Section 6.3).

This extension defines no data for `ext`. A message MUST NOT carry `reuse/v1` in `ext`, and a
receiver that implements this extension MUST ignore it there.

## 4. Processing by the Responder

A responder that implements this extension SHOULD index the constructions it holds by the identity
hash of the goal each claims to satisfy, computed with its own implementation of each language's
normalization. In answer to a lookup, it:

- SHOULD list only constructions that it can supply in answer to `fetch` ([CORE], Section 6.2);
- MAY list only some of the constructions it knows, for example the most recent, or those it has
  itself checked; and
- SHOULD respond with an empty `constructions`, rather than a failure, if it knows none.

A responder that answers `solve` MAY use its own index to find a construction for an equivalent
goal. Since its result must be a construction for the goal of the `solve` ([CORE], Section 6.3),
it responds with a construction whose `goal` is that goal's content hash, and whose term it
expects to satisfy that goal.

## 5. Processing by the Requester

A requester obtains each listed construction with `fetch` ([CORE], Section 6.2), from the
responder or from any other node, and checks its content hash as that section requires.

A construction obtained through this extension claims to satisfy an equivalent goal, not
necessarily the requester's own. A requester:

- SHOULD obtain the goal that the construction's `goal` names, and confirm that its identity hash
  is the one looked up, before doing further work with the construction; and
- MUST check the construction's term against its own goal, with a checker of its own choosing,
  before relying on it as a construction for that goal ([CORE], Section 6.3).

The holes of such a construction are goals like any other, and may be the subject of further
calls.

## 6. Security Considerations

**Correctness is unaffected.** Every construction obtained through this extension is checked
against the requester's goal before it is relied on, so neither a faulty responder nor a
disagreement between implementations of a normalization can cause an invalid construction to be
accepted. Either can cause a lookup to return constructions that fail to check.

**Normalization disagreement.** Nodes that normalize a goal differently compute different
identity hashes, and fail to find each other's constructions. Each language definition that
specifies a normalization SHOULD accompany it with test vectors of goals and their normal forms.

**Resource exhaustion.** A responder may list many constructions, each of which a requester may
fetch and check. A requester may fetch as few as it chooses.

**Disclosure.** An identity hash reveals as much about a goal as its content hash, and also
reveals which goals the requester considers equivalent to it: any node that holds a goal can
compute its identity hash and recognize lookups for it.

## 7. References

### 7.1. Normative References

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
