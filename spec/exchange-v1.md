# Cronch Federation Protocol: Fair Exchange (`exchange/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `exchange/v1`, an extension to the core of the Cronch federation protocol
by which a requester offers a price for a construction, and a solver answers with a **sealed
construction**: the construction's header, which commits to its term, and the term encrypted under
a key whose SHA-256 digest is the **lock**. The requester pays by a means that releases the price
only when the key is disclosed, such as a hash-locked payment. Once it has the key, it opens the
term, and checks it as the core requires. If the term does not satisfy the goal, the requester can
show an **arbiter** named in its offer that the solver sold a term that fails, without the
solver's cooperation. A sealed construction can also carry a proof that its term is valid.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

The core checks every result ([CORE], Section 6.3), so a requester never needs to trust that a
construction is valid. Payment needs more. A term that the requester can check is a term it can
copy, so a solver that discloses it before payment may not be paid, and a requester that pays
before it sees the term may pay for one that fails. Fair exchange is not possible between two
parties alone [PG99]. Every protocol for it relies on a third party, and differs in how little that
party must do.

This extension makes the third party's work as small as the problems allow:

- The solver commits to its term before it is paid. The content hash of a construction commits to
  the SHA-256 digest of its term ([CORE], Section 3.1), so its header serves as the commitment,
  and the term itself is sent encrypted (Section 5).
- Payment is conditioned on disclosure of the key, and the lock is the SHA-256 digest of the key.
  This is the condition of a hash-locked payment, as used by the Interledger Protocol [ILPV4],
  the Lightning Network [BOLT11] and Bitcoin [BIP199]. A party that releases the price on
  disclosure of the key, such as a ledger, needs to check only a SHA-256 preimage (Section 7).
- If the opened term does not satisfy the goal, the requester sends the signed offer, the signed
  sealed construction and the key to the arbiter. The arbiter opens and checks the term, and
  states a signed **ruling** (Section 8). The arbiter is involved only in a dispute, and learns
  the term only then. This is an optimistic fair exchange in the sense of [ASW98], and its dispute
  is the re-check that [FAIRSWAP] performs by other means.
- A sealed construction MAY carry a proof that the encrypted term satisfies the goal (Section 6).
  With a zero-knowledge proof that the requester trusts, no arbiter is needed. This is a
  zero-knowledge contingent payment [ZKCP] [CGGN17].

The following are outside the scope of this document: the means of payment, and the movement of
money that a ruling causes; the proof systems of Section 6; the association of the keys of solvers
and arbiters with the parties that hold them; and constructions with holes or dependencies, which
this version does not sell (Section 4).

`exchange-v1.cddl`, which accompanies this document, defines the structure of the extension's
data, calls and results in CDDL [RFC8610]. It is normative, together with the requirements in this
document that CDDL cannot express. It refers to the rule `hash` and `construction-header` of
`core.cddl`, and to the rules `key` and `signatures` of `signed-v1.cddl`, which it repeats.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and in [SIGNED], Section 1.3, and
the following:

Offer
: A `solve` call that carries `exchange/v1` data, which states a price (Section 3).

Solver
: The responder to an offer.

Price
: The amount that the requester offers to pay for a construction, in one or more units.

Key
: The 32 bytes under which a sealed construction's term is encrypted.

Lock
: The SHA-256 digest of the key.

Sealed construction
: A solver's answer to an offer: the header of a construction, its term encrypted under the key,
  and the lock (Section 4).

Opening
: Recovering the term of a sealed construction from its key (Section 5).

Arbiter
: A node, named in an offer, that rules on disputes about it (Section 8).

Ruling
: An arbiter's signed statement of whether the term of a sealed construction satisfies its goal.

## 2. Overview

Note: An exchange proceeds as follows.

1. The requester sends an offer: a signed `solve` whose `exchange/v1` data states the price, and
   optionally an arbiter.
2. The solver answers with a signed sealed construction, or with any result that `solve`
   otherwise permits.
3. The requester checks the sealed construction (Section 4.1), and pays by a means that releases
   the price on disclosure of the key (Section 7).
4. The solver discloses the key, and in doing so is paid.
5. The requester opens the term (Section 5), and checks the construction as [CORE], Section 6.3,
   requires.
6. If the construction fails its check, the requester sends a dispute to the arbiter, which rules
   on it (Section 8).

```mermaid
sequenceDiagram
    autonumber
    participant R as Requester
    participant S as Solver
    participant P as Means of payment
    participant A as Arbiter
    R->>S: solve, signed, with an offer: price and arbiter (Section 3)
    S-->>R: a sealed construction, signed (Section 4)
    R->>R: check the sealed construction (Section 4.1)
    R->>P: hold the price, locked by the lock's digest (Section 7)
    S->>P: disclose the key
    P-->>S: the price
    P-->>R: the key
    R->>R: open the term (Section 5), and check the construction
    opt the construction fails its check
        R->>A: exchange/v1:dispute, with the offer, the response and the key (Section 8)
        A->>A: open the term, and check the construction
        A-->>R: exchange/v1:ruling, valid or invalid, signed
    end
```

## 3. Offers

```cddl
offer = {
  "price": { + unit => amount },
  ? "arbiter": key,
}

unit = extension-name
amount = uint
```

The data of the extension is the byte string under the key `exchange/v1` in an envelope's `ext`
([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE], Section 2,
and MUST match the rule `offer` of `exchange-v1.cddl`, whose rule `extension-name` is that of
[CORE].

`price`
: A map from each unit in which the requester offers to pay to the amount, as a count of the
  unit's quantum. A unit is named as in [BUDGET], Section 3. Money is named as in [BUDGET],
  Section 3.2: `budget/v1:iso4217_<code>_e<k>` for a currency of ISO 4217, such as
  `budget/v1:iso4217_usd_e6` for millionths of a US dollar, and `budget/v1:dti_<code>_e<k>` for a
  digital token. If the map has more than one unit, the requester offers to pay the amount in any
  one of them, at the solver's choice.

`arbiter`
: Optional. The key of the arbiter ([SIGNED], Section 2). An offer
  without an arbiter admits no dispute (Section 8).

The map is closed, as are the maps of the core ([CORE], Section 2.3).

`exchange/v1` data applies only to a `solve` call. An offer MUST list `exchange/v1` in
`required`, MUST carry `signed/v1` [SIGNED], and MUST list `signed/v1` in `required`, so that only
a responder that implements this extension acts on it, and so that the offer is attributable to
the requester's key. No name of this extension is a requirement other than its namespace.

A receiver that implements this extension MUST discard, without responding, a message:

- whose `exchange/v1` data violates the encoding profile or does not match `exchange-v1.cddl`;
- that carries `exchange/v1` data and whose payload is not a `solve` call;
- that carries `exchange/v1` data and in which `exchange/v1` or `signed/v1` is not required; or
- whose call or result has a `type` qualified by `exchange/v1` and does not match the rules of
  this document.

A solver that does not accept the price MAY respond with the reason `refused`. A solver MAY also
answer an offer with an unsealed construction, which discloses it without payment, or with a
failure.

Note: A unit that a requester names in a price is not a limit of `budget/v1`, and a price is not a
budget. An offer may carry both.

## 4. Sealed Constructions

```cddl
sealed = {
  "type": "exchange/v1:sealed",
  "header": sealed-header,
  "ciphertext": bstr,
  "lock": hash,
  ? "pay_to": tstr .ne "",
  ? "proof": validity-proof,
}

sealed-header = {
  "type": "construction",
  "goal": hash,
  "term": hash,
  "holes": [],
  "deps": [],
}

validity-proof = {
  "system": tstr .ne "",
  "proof": bstr .ne h'',
}
```

`exchange/v1:sealed` is a result of `solve` ([CORE], Section 6.5), permitted only in answer to an
offer.

`header`
: The header ([CORE], Section 3.1) of the construction being sold. Its `holes` and `deps` MUST be
  empty: this version sells only complete constructions that use no other constructions. The
  **sealed content hash** is the content hash that this header determines.

`ciphertext`
: The construction's term, encrypted under the key as Section 5 specifies. It MUST be at
  least 16 bytes long, the length of the tag.

`lock`
: The lock: the SHA-256 digest [FIPS180-4] of the key, encoded as a hash ([CORE], Section 3.2).

`pay_to`
: Optional. A URI [RFC3986] that states where, and by what means, the price is to be paid, such
  as a `lightning:` URI holding a BOLT 11 invoice [BOLT11] whose payment hash is the lock's
  digest. Its scheme determines its meaning, which this document does not define.

`proof`
: Optional. A proof that the term satisfies the goal (Section 6). `system` names the proof
  system, and `proof` is the proof, in the encoding that the system defines.

The envelope of a response whose result is a sealed construction MUST carry `signed/v1`, and MUST
list `signed/v1` in `required`, so that the sealed construction is attributable to the solver's
key. The solver SHOULD name the offer's `key` as the `audience` of its signature ([SIGNED],
Section 8).

A solver MUST use a fresh key, chosen uniformly at random by a cryptographically secure random
number generator, for each sealed construction, and MUST NOT disclose it before it has assurance
that it will be paid (Section 7).

### 4.1. Processing by the Requester

A requester that implements this extension MUST discard a response whose result is a sealed
construction, in addition to the responses that [CORE], Section 6.3, requires it to discard, if:

- the call it answers is not an offer;
- the header's `goal` is not the content hash of the goal in the offer; or
- the response's `signed/v1` signature does not verify ([SIGNED], Section 5).

A sealed construction that is not discarded shows the requester the content hash of the
construction that it would obtain, under the solver's signature. It does not show that the
construction satisfies the goal. The requester decides whether to pay, and SHOULD pay only by a
means that releases the price on disclosure of the key (Section 7).

## 5. Opening

The term is encrypted with AEAD_CHACHA20_POLY1305 [RFC8439], Section 2.8, with:

- the key as the 256-bit key;
- 12 bytes of value zero as the nonce;
- the sealed content hash, encoded as a hash ([CORE], Section 3.2), as the additional
  authenticated data; and
- the term as the plaintext.

`ciphertext` is the concatenation of the encrypted term and the 16-byte tag.

Note: The nonce is fixed because each key encrypts exactly one plaintext (Section 4). The
additional authenticated data binds the ciphertext to the header that commits to its term.
AEAD_CHACHA20_POLY1305 is the algorithm that COSE identifies as `ChaCha20/Poly1305` [RFC9053].

To open a sealed construction with a candidate key, a party:

1. checks that the key is 32 bytes long, and that its SHA-256 digest is the lock's digest;
2. decrypts `ciphertext` as [RFC8439], Section 2.8, specifies, which fails if the tag does not
   verify; and
3. checks that the SHA-256 digest of the plaintext is the digest that the header's `term` holds.

If each step succeeds, the plaintext is the term, and the construction whose fields are the
header's `goal`, that term, and no holes or dependencies has the sealed content hash. Otherwise,
the opening fails.

A requester that has opened a sealed construction MUST check the construction before relying on
it ([CORE], Section 6.3).

## 6. Validity Proofs

A validity proof shows, for a goal G, a sealed construction's header H, its `ciphertext` C and its
`lock` L, that there are a key and a term such that:

1. opening C with the key yields the term (Section 5); and
2. the construction for G with that term and no holes or dependencies is accepted by the language
   definition of G's `spec_lang` ([CORE], Section 7), given the objects of G's `context`.

The proof systems, the names by which `system` identifies them, the checker that each proves the
acceptance of, and their encoding of G, H, C and L as public inputs, are outside the scope of this
document.

A requester MUST NOT rely on a validity proof whose system it has not chosen to trust, and MUST
NOT rely on a proof that it has not verified. A requester that does not rely on a proof processes
the sealed construction as if it carried none. A validity proof does not replace the check of
[CORE], Section 6.3, once the term is opened.

A requester that relies on a validity proof SHOULD require that its system be zero-knowledge. A
proof system that is sound but not zero-knowledge can disclose the term without payment.
Zero-knowledge MUST hold even if the requester chose the system's public parameters: [CGGN17]
shows that a requester can otherwise obtain the term from a proof, and [FUCHSBAUER19] shows that
witness indistinguishability does not suffice.

## 7. Payment

The key serves as the preimage, and the lock's digest as the condition, of a hash-locked payment:
the `fulfillment` and `executionCondition` of the Interledger Protocol [ILPV4], the payment
preimage and `payment_hash` of the Lightning Network [BOLT11], or the preimage and digest of a
Bitcoin hashed timelock contract [BIP199], each of which is the SHA-256 digest of a 32-byte value.

A requester SHOULD pay by a means that:

- releases the price to the solver only on disclosure of the key; and
- returns the price to the requester if the key is not disclosed within a time that the means
  defines.

A solver SHOULD NOT disclose the key until the price is held by such a means. The means of
payment, the units it pays in, and the times it allows are outside the scope of this document.

A means of payment that releases the price on disclosure of a key releases it whether or not the
term satisfies the goal. A requester that pays by such a means, without a validity proof that it
relies on (Section 6), relies on the arbiter, if the offer names one, to recover the price.

Note: An arbiter that also holds the price can instead release it only once it has opened and
checked the term, as an escrow agent. The dispute of Section 8 then precedes every payment. This
document does not distinguish the two arrangements.

## 8. Disputes

```cddl
dispute = {
  "type": "exchange/v1:dispute",
  "offer": bstr,
  "response": bstr,
  "key": bstr .size 32,
}

ruling = {
  "type": "exchange/v1:ruling",
  "request": hash,
  "construction": hash,
  "verdict": "valid" / "invalid",
  "arbiter": key,
  "signature": signatures,
}
```

`exchange/v1:dispute` is a call ([CORE], Section 6.5), sent to the arbiter named in an offer. It
permits the result `exchange/v1:ruling`, and a failure.

`offer`
: The encoding of the offer's envelope, as the requester sent it.

`response`
: The encoding of the envelope of the response whose result is the sealed construction, as the
  requester received it.

`key`
: The key that the solver disclosed.

The envelope of a dispute MUST carry `signed/v1`, and MUST list `signed/v1` in `required`.

### 8.1. Processing by the Arbiter

An arbiter that implements this extension decodes `offer` and `response` as envelopes ([CORE],
Section 8), and MUST respond to the dispute with a failure with the reason
`exchange/v1:evidence` (Section 9), without ruling, if:

- either fails to decode, or does not conform to [CORE] or to this document;
- `offer` is not an offer, or its `arbiter` is absent or is not the arbiter's key;
- the signatures of `offer` do not verify by the conditions 1 and 2 of [SIGNED], Section 5;
- the dispute is not signed by the offer's `key`;
- `response` is not a response whose `request` is the request hash of `offer`, or its result is
  not a sealed construction that the requester would not discard (Section 4.1); or
- `key` is not the key of the sealed construction: its SHA-256 digest is not the lock's digest.

Otherwise, the arbiter opens the sealed construction with `key` (Section 5), and checks the
construction, with a checker of its choosing, as a requester would ([CORE], Section 6.3). It
obtains the objects of the goal's `context` as any requester would, for example by `fetch`. It
then responds with a ruling, whose `verdict` is:

- `valid`, if the opening succeeds and the checker accepts the construction; and
- `invalid`, if the opening fails or the checker rejects the construction.

An arbiter MAY respond with the reason `refused`, for example if it cannot obtain the objects of
the context. It MUST NOT respond with a ruling whose verdict it has not established.

Note: Since the key's digest is the lock, an opening that fails shows that the solver disclosed the
key of a ciphertext that does not contain the term it committed to. An `invalid` verdict thus
attributes the failure to the solver's signed sealed construction, whatever the cause.

### 8.2. Rulings

`request`
: The request hash of the offer.

`construction`
: The sealed content hash.

`verdict`
: `valid` or `invalid`, as Section 8.1 specifies.

`arbiter`
: The arbiter's key ([SIGNED], Section 2).

`signature`
: The signatures of the ruling's signed bytes under `arbiter`, one by each of its public keys, as
  `signature` of [SIGNED], Section 2.

The **signed bytes** of a ruling are the concatenation of the 26-byte domain-separation prefix
consisting of the ASCII characters `cronch/exchange/v1/ruling` followed by one byte of value zero,
and the encoding, in the profile of [CORE], Section 2, of the ruling without `signature`. An
arbiter signs them as [SIGNED], Section 4, specifies for an envelope.

A requester MUST discard a response whose result is a ruling if:

- the response does not answer a dispute ([CORE], Section 6.3);
- the ruling's `request` is not the request hash of the dispute's offer, or its `construction` is
  not the sealed content hash of the dispute's sealed construction;
- the ruling's `arbiter` is not the offer's `arbiter`; or
- the ruling's signatures do not verify under `arbiter`, by the conditions 1 and 2 of [SIGNED],
  Section 5, applied to its signed bytes.

A ruling is an attestation by the arbiter. Its effect on payment is defined by the means of
payment, or by agreement between the parties, and not by this document. A ruling is not an
object, has no content hash, and is not supplied in answer to `fetch`. Its signature is
independent of any `signed/v1` signature of the response that carries it, so that it may be kept,
and shown to others, apart from that response.

## 9. Failure Reason

This extension defines one failure reason ([CORE], Section 5.3):

`exchange/v1:evidence`
: The dispute's evidence does not establish an exchange that the arbiter can rule on
  (Section 8.1).

A failure with this reason MAY carry a `detail`, which, if present, MUST be UTF-8 text [RFC3629]
intended for people. A receiver MUST NOT act on its content. A receiver that does not implement
this extension treats the reason as `unsolved` ([CORE], Section 5.3).

## 10. Security Considerations

**What the requester learns before paying.** A sealed construction discloses the content hash of
the construction, the goal's being solved, and the length of the term, which the length of
`ciphertext` reveals. A requester that requires confidentiality of the length may refuse sealed
constructions, and a solver may pad the term if the goal's language allows it.

**Keys.** The key both encrypts the term and releases the price. A key that is reused, or that can
be guessed, discloses the term without payment. A solver that discloses the key before the price
is held (Section 7) may not be paid.

**Arbiters are trusted.** An arbiter is trusted to rule faithfully, and its checker is trusted to
be correct. A requester and a solver that accept an offer accept its arbiter. The arbiter learns
the term of every construction disputed before it. An offer without an arbiter leaves a requester
that pays without a validity proof with no recourse.

**False disputes.** A requester may dispute a valid construction in the hope of recovering the
price. The arbiter's check prevents this from succeeding, and the verdict `valid` attributes the
attempt to the requester's signed dispute. Means of payment may require a deposit from the party
that disputes.

**Validity proofs.** A validity proof is only as sound as its system and its checker. A proof
system that requires trusted parameters is only as zero-knowledge as their generation (Section 6).

**Replay.** A sealed construction answers exactly one offer, by its request hash, and a ruling
names that request hash and the sealed content hash, so neither can be presented as evidence of
another exchange. The offer's nonce distinguishes offers that are otherwise identical.

**Signatures.** The domain-separation prefix of a ruling (Section 8.2) prevents its signature
from being valid as a `signed/v1` signature or an `execution/v1` receipt, and conversely.

**Resale.** A requester that has opened a term holds it, and may disclose it to others. This
document does not restrict what a requester does with a term it has paid for.

## 11. References

### 11.1. Normative References

[BUDGET]
: "Cronch Federation Protocol: Budgets", version 1, `spec/budget-v1.md`.

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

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

[RFC3986]
: Berners-Lee, T., Fielding, R., and L. Masinter, "Uniform Resource Identifier (URI): Generic
  Syntax", STD 66, RFC 3986, January 2005, <https://www.rfc-editor.org/info/rfc3986>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8439]
: Nir, Y. and A. Langley, "ChaCha20 and Poly1305 for IETF Protocols", RFC 8439, June 2018,
  <https://www.rfc-editor.org/info/rfc8439>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

### 11.2. Informative References

[ASW98]
: Asokan, N., Shoup, V., and M. Waidner, "Optimistic Fair Exchange of Digital Signatures",
  EUROCRYPT 1998, <https://eprint.iacr.org/1997/015>.

[BIP199]
: Fry, S. and S. Bowe, "Hashed Time-Locked Contract transactions", BIP 199,
  <https://github.com/bitcoin/bips/blob/master/bip-0199.mediawiki>.

[BOLT11]
: Lightning Network Specifications, "BOLT #11: Invoice Protocol for Lightning Payments",
  <https://github.com/lightning/bolts/blob/master/11-payment-encoding.md>.

[CGGN17]
: Campanelli, M., Gennaro, R., Goldfeder, S., and L. Nizzardo, "Zero-Knowledge Contingent
  Payments Revisited: Attacks and Payments for Services", ACM CCS 2017,
  <https://eprint.iacr.org/2017/566>.

[FAIRSWAP]
: Dziembowski, S., Eckey, L., and S. Faust, "FairSwap: How to fairly exchange digital goods", ACM
  CCS 2018, <https://eprint.iacr.org/2018/740>.

[FUCHSBAUER19]
: Fuchsbauer, G., "WI Is Not Enough: Zero-Knowledge Contingent (Service) Payments Revisited", ACM
  CCS 2019, <https://doi.org/10.1145/3319535.3354234>.

[ILPV4]
: Interledger, "Interledger Protocol V4 (ILPv4)", Interledger RFC 27,
  <https://github.com/interledger/rfcs/blob/main/0027-interledger-protocol-4/0027-interledger-protocol-4.md>.

[PG99]
: Pagnia, H. and F. C. Gärtner, "On the Impossibility of Fair Exchange without a Trusted Third
  Party", Technical Report TUD-BS-1999-02, Darmstadt University of Technology, 1999.

[RFC9053]
: Schaad, J., "CBOR Object Signing and Encryption (COSE): Initial Algorithms", RFC 9053, August
  2022, <https://www.rfc-editor.org/info/rfc9053>.

[ZKCP]
: Maxwell, G., "The first successful Zero-Knowledge Contingent Payment", 2016,
  <https://bitcoincore.org/en/2016/02/26/zero-knowledge-contingent-payments-announcement/>.
