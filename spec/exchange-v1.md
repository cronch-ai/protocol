# Cronch Federation Protocol: Fair Exchange (`exchange/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `exchange/v1`, an extension to the core of the Cronch federation protocol
by which a requester offers a price for a construction, and a solver answers with a **sealed
construction**: the construction's content hash, and the construction encrypted under a key whose
SHA-256 digest is the **lock**. The requester pays by a means that releases the price
only when the key is disclosed, such as a hash-locked payment. Once it has the key, it opens the
construction, and checks it as the core requires. If it does not satisfy the goal, the requester can
show an **arbiter** named in its offer that the solver sold a construction that fails, without
the solver's cooperation. A sealed construction can also carry a proof that it is valid.

That is one of the extension's two modes, the **sale**: one construction, sold in private to one
requester. The other is the **bounty**: a requester posts a price for a goal on a public **log**,
anyone answers on that log, first with a digest of its answer and then with the answer, and the
price is divided among the answers that first close the goal together, each by the time from its
goal's opening to its commit. The two modes share the offer, the units of the price, and the rule
that the goal as written decides what is paid for.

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

- The solver commits to its construction before it is paid. The content hash of a construction is
  the SHA-256 digest of its encoding ([CORE], Section 3.1), so it serves as the commitment, and
  the construction itself is sent encrypted (Section 5).
- Payment is conditioned on disclosure of the key, and the lock is the SHA-256 digest of the key.
  This is the condition of a hash-locked payment, as used by the Interledger Protocol [ILPV4],
  the Lightning Network [BOLT11] and Bitcoin [BIP199]. A party that releases the price on
  disclosure of the key, such as a ledger, needs to check only a SHA-256 preimage (Section 7).
- If the opened term does not satisfy the goal, the requester sends the signed offer, the signed
  sealed construction and the key to the arbiter. The arbiter opens and checks the construction, and
  states a signed **ruling** (Section 8). The arbiter is involved only in a dispute, and learns
  the term only then. This is an optimistic fair exchange in the sense of [ASW98], and its dispute
  is the re-check that [FAIRSWAP] performs by other means.
- A sealed construction MAY carry a proof that the encrypted construction satisfies the goal (Section 6).
  With a zero-knowledge proof that the requester trusts, no arbiter is needed. This is a
  zero-knowledge contingent payment [ZKCP] [CGGN17].

A sale has one solver, and a construction that no one else sees until it is paid for. A bounty
has neither. Its goal is public, and its answers come from anyone, in parts: a construction that
leaves holes ([CORE], Section 4.3) is an answer, and each hole is a goal that anyone may answer in
turn. A bounty therefore needs an order of events that every party accepts, in place of a sealed
construction:

- Each answer is recorded twice on an append-only log (Section 9): as a **commit**, a digest that
  discloses nothing, and then as a **reveal**, the answer itself (Section 10). The time of the
  commit is the answer's time, so a party that copies a revealed answer is later than its author.
- The log's **host** gives each entry the time at which it received it, and each entry names the
  one before it by hash, so the hash of an entry fixes every entry before it. **Witnesses** sign
  the hashes that they have seen, so that a host cannot show different logs to different parties.
- The offer lists the requester's checkers, each as a link to its program (Section 3). The
  division of the price is a function of the log and of those checkers' results (Section 11).
  Any party that holds both computes the same payments.

The following are outside the scope of this document: the means of payment, the holding of a
bounty's price, and the movement of money that a ruling or a payout causes; the proof systems of
Section 6; the association of the keys of solvers, arbiters, hosts and witnesses, and of the
identifiers of parties, with those that hold them; and, in a sale, constructions that link to
other objects, which this version does not sell (Section 4).

`exchange-v1.cddl`, which accompanies this document, defines the structure of the extension's
data, calls and results in CDDL [RFC8610]. It is normative, together with the requirements in this
document that CDDL cannot express. It refers to the rules `hash`, `link`, `construction` and
`extension-name` of `core.cddl`, and to the rules `key` and `signatures` of `signed-v1.cddl`,
which it repeats.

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

Sale, Bounty
: The two modes of an offer: a price for one sealed construction from the solver that the offer
  is sent to, or a price for the answers that first close the goal on a log.

Solver
: The responder to an offer of a sale.

Price
: The amount that the requester offers to pay for a construction, in one or more units.

Key
: The 32 bytes under which a sealed construction is encrypted.

Lock
: The SHA-256 digest of the key.

Sealed construction
: A solver's answer to an offer: the content hash of a construction, the construction encrypted
  under the key, and the lock (Section 4).

Opening
: Recovering a sealed construction from its key (Section 5).

Arbiter
: A node, named in an offer, that rules on disputes about it (Section 8).

Ruling
: An arbiter's signed statement of whether a sealed construction satisfies its goal.

Log
: An append-only sequence of entries, kept by its host (Section 9).

Host
: The node that keeps a log, and gives each entry its time.

Witness
: A node that signs the heads of a log that it has seen.

Head
: The number of entries in a log, and the hash of the last of them.

Party
: The sender of an answer, named by a decentralized identifier [DID-CORE]: the identity that is
  paid.

Holder
: The party that holds a bounty's price until it is paid or returned.

Commit, Reveal
: The two entries by which an answer is recorded: a digest of it, and then the answer
  (Section 10).

Answer
: A commit and the reveal that it commits to: a party's construction for a goal.

Effort
: The time from the opening of an answer's goal to the answer's commit (Section 11).

## 2. Overview

Note: A sale proceeds as follows.

1. The requester sends an offer: a signed `solve` whose `exchange/v1` data states the price, and
   optionally an arbiter.
2. The solver answers with a signed sealed construction, or with any result that `solve`
   otherwise permits.
3. The requester checks the sealed construction (Section 4.1), and pays by a means that releases
   the price on disclosure of the key (Section 7).
4. The solver discloses the key, and in doing so is paid.
5. The requester opens the construction (Section 5), and checks the construction as [CORE], Section 6.3,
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
    R->>R: open the construction (Section 5), and check the construction
    opt the construction fails its check
        R->>A: exchange/v1:dispute, with the offer, the response and the key (Section 8)
        A->>A: open the construction, and check the construction
        A-->>R: exchange/v1:ruling, valid or invalid, signed
    end
```

Note: A bounty proceeds as follows. The times are those of the example that Section 11.4 works
through.

1. The requester sends an offer to the host of a log: a signed `solve` whose `exchange/v1` data
   states the price, the log, the holder and the requester's checkers. The host appends it to the
   log, at time 0. The goal of the `solve` is open from then.
2. A party that has a construction for an open goal sends the host a commit, and then a reveal.
   Cy's construction for the goal has two holes, H1 and H2, and Cy commits and reveals at 1. Each
   hole is open from the reveal, the first time that anyone but Cy can see it.
3. Other parties answer the holes in the same way: Bo commits a construction for H1 at 4, and Di
   one for H2 at 10. The goal is then closed.
4. The holder checks each revealed construction with the offer's checkers, and divides the price
   by effort: 1 for Cy, 3 for Bo and 9 for Di, of 13.

```mermaid
sequenceDiagram
    autonumber
    participant R as Requester
    participant L as Host of the log
    participant C as Cy
    participant B as Bo
    participant D as Di
    R->>L: solve, signed, with an offer: price, log, holder and checkers (Section 3)
    L-->>R: the entry, at time 0
    C->>L: exchange/v1:commit, then exchange/v1:reveal, at 1 (Section 10)
    B->>L: exchange/v1:commit, at 4, then exchange/v1:reveal
    D->>L: exchange/v1:commit, at 10, then exchange/v1:reveal
    Note over R,D: the holder pays 1/13, 3/13 and 9/13 of the price (Section 11)
```

## 3. Offers

```cddl
offer = sale / bounty

sale = {
  "price": { + unit => amount },
  ? "arbiter": key,
}

bounty = {
  "price": { unit => amount },
  "holder": party,
  "log": hash,
  "checkers": { + hash-text => rule },
  ? "expiry": duration,
}

unit = extension-name
amount = uint
party = tstr .regexp "did:[a-z0-9]+:[A-Za-z0-9._%:-]+"
duration = uint .ge 1
hash-text = tstr .regexp "bafyrei[a-z2-7]{52}"
rule = { "any": [+ link] } / { "all": [+ link] }
```

The data of the extension is the byte string under the key `exchange/v1` in an envelope's `ext`
([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE], Section 2,
and MUST match the rule `offer` of `exchange-v1.cddl`, whose rules `extension-name` and `link`
are those of [CORE].

An offer is of a **sale** if its data matches the rule `sale`, and of a **bounty** if it matches
the rule `bounty`. The two have no key but `price` in common, so an offer is of exactly one mode.

`price`
: A map from each unit in which the requester offers to pay to the amount, as a count of the
  unit's quantum. A unit is named as in [BUDGET], Section 3. Money is named as in [BUDGET],
  Section 3.2: `budget/v1:iso4217_<code>_e<k>` for a currency of ISO 4217, such as
  `budget/v1:iso4217_usd_e6` for millionths of a US dollar, and `budget/v1:dti_<code>_e<k>` for a
  digital token. In a sale, if the map has more than one unit, the requester offers to pay the
  amount in any one of them, at the solver's choice. In a bounty, the map MUST have exactly one
  unit, since the price is divided (Section 11.2).

`arbiter`
: Optional, in a sale. The key of the arbiter ([SIGNED], Section 2). An offer
  without an arbiter admits no dispute (Section 8).

`holder`
: In a bounty, the party that holds the price until it is paid or returned. An answer by the
  holder has no effort, and is not paid (Section 11.2).

`log`
: In a bounty, the name of the log on which the bounty is posted (Section 9.1). An offer of a
  bounty is sent to that log's host.

`checkers`
: In a bounty, the requester's checkers: for each language in which the requester accepts
  answers, a rule. Each key MUST be the text representation of the content hash of a language
  ([CORE], Section 3.2), which is how a map names a language, since a key is a text string
  ([CORE], Section 2.1). A rule is `any` or `all` of a list of checkers, and each is named as a
  check receipt names its `checker`: by a link to the object that is its program ([CORE],
  Section 4.5). The links of a rule MUST appear in strictly ascending bytewise order, and
  therefore without repetition. Section 11.1 defines what a rule accepts.

`expiry`
: Optional, in a bounty. A duration, in the quantum of the log's clock, from the time of the
  offer's entry on the log. The price is paid only for answers that close the goal within it
  (Section 11.3). A bounty without `expiry` does not expire.

A party is named by a decentralized identifier [DID-CORE], such as `did:web:node.example` or a
`did:key`. Two parties are the same only if their identifiers are equal as text.

Each map is closed, as are the maps of the core ([CORE], Section 2.3).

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

A solver that does not accept the price of a sale MAY respond with the reason `refused`. A solver
MAY also answer such an offer with an unsealed construction, which discloses it without payment,
or with a failure.

Note: A unit that a requester names in a price is not a limit of `budget/v1`, and a price is not a
budget. An offer may carry both.

### 3.1. The Goal Is the Contract

In both modes, what is paid for is a construction that satisfies the goal of the offer's `solve`,
under the rules of the goal's language ([CORE], Section 7), and nothing else. An arbiter rules
(Section 8.1), and a holder pays (Section 11), by that check alone. A goal that does not state
what its requester meant is paid for as it is written.

Note: A goal is an object, so the offer's signature commits the requester to every byte of it and,
through its links, of every object it refers to ([CORE], Section 3.1).

## 4. Sealed Constructions

```cddl
sealed = {
  "type": "exchange/v1:sealed",
  "construction": hash,
  "ciphertext": bstr,
  "lock": hash,
  ? "pay_to": tstr .ne "",
  ? "proof": validity-proof,
}

validity-proof = {
  "system": tstr .ne "",
  "proof": bstr .ne h'',
}
```

`exchange/v1:sealed` is a result of `solve` ([CORE], Section 6.5), permitted only in answer to an
offer of a sale. Sections 4 to 8 specify the sale.

`construction`
: The content hash of the construction being sold: the **sealed content hash**. The construction
  MUST contain no link: this version sells only complete constructions that use no other
  objects.

`ciphertext`
: The encoding of the construction, encrypted under the key as Section 5 specifies. It MUST be at
  least 16 bytes long, the length of the tag.

`lock`
: The lock: the SHA-256 digest [FIPS180-4] of the key, encoded as a hash ([CORE], Section 3.2).

`pay_to`
: Optional. A URI [RFC3986] that states where, and by what means, the price is to be paid, such
  as a `lightning:` URI holding a BOLT 11 invoice [BOLT11] whose payment hash is the lock's
  digest. Its scheme determines its meaning, which this document does not define.

`proof`
: Optional. A proof that the construction satisfies the goal (Section 6). `system` names the proof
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

- the call it answers is not an offer of a sale;
- the response's `signed/v1` signature does not verify ([SIGNED], Section 5).

A sealed construction that is not discarded shows the requester the content hash of the
construction that it would obtain, under the solver's signature. It does not show that the
construction satisfies the goal. The requester decides whether to pay, and SHOULD pay only by a
means that releases the price on disclosure of the key (Section 7).

## 5. Opening

The construction is encrypted with AEAD_CHACHA20_POLY1305 [RFC8439], Section 2.8, with:

- the key as the 256-bit key;
- 12 bytes of value zero as the nonce;
- the sealed content hash, encoded as a hash ([CORE], Section 3.2), as the additional
  authenticated data; and
- the encoding of the construction as the plaintext.

`ciphertext` is the concatenation of the encrypted construction and the 16-byte tag.

Note: The nonce is fixed because each key encrypts exactly one plaintext (Section 4). The
additional authenticated data binds the ciphertext to the content hash that commits to it.
AEAD_CHACHA20_POLY1305 is the algorithm that COSE identifies as `ChaCha20/Poly1305` [RFC9053].

To open a sealed construction with a candidate key, a party:

1. checks that the key is 32 bytes long, and that its SHA-256 digest is the lock's digest;
2. decrypts `ciphertext` as [RFC8439], Section 2.8, specifies, which fails if the tag does not
   verify; and
3. checks that the SHA-256 digest of the plaintext is the sealed content hash, and that the
   plaintext is the encoding of a construction that conforms to [CORE] and contains no link.

If each step succeeds, the plaintext is the construction. Otherwise, the opening fails.

A requester that has opened a sealed construction MUST check the construction before relying on
it ([CORE], Section 6.3).

## 6. Validity Proofs

A validity proof shows, for a goal G, a sealed content hash H, a `ciphertext` C and a `lock` L,
that there are a key and a construction such that:

1. opening C with the key yields the construction (Section 5); and
2. the construction satisfies G under the rules of G's language ([CORE], Section 7), given the
   objects that G links to.

The proof systems, the names by which `system` identifies them, the checker that each proves the
acceptance of, and their encoding of G, H, C and L as public inputs, are outside the scope of this
document.

A requester MUST NOT rely on a validity proof whose system it has not chosen to trust, and MUST
NOT rely on a proof that it has not verified. A requester that does not rely on a proof processes
the sealed construction as if it carried none. A validity proof does not replace the check of
[CORE], Section 6.3, once the construction is opened.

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
`exchange/v1:evidence` (Section 13), without ruling, if:

- either fails to decode, or does not conform to [CORE] or to this document;
- `offer` is not an offer of a sale, or its `arbiter` is absent or is not the arbiter's key;
- the signatures of `offer` do not verify by the conditions 1 and 2 of [SIGNED], Section 5;
- the dispute is not signed by the offer's `key`;
- `response` is not a response whose `request` is the request hash of `offer`, or its result is
  not a sealed construction that the requester would not discard (Section 4.1); or
- `key` is not the key of the sealed construction: its SHA-256 digest is not the lock's digest.

Otherwise, the arbiter opens the sealed construction with `key` (Section 5), and checks the
construction, with a checker of its choosing, as a requester would ([CORE], Section 6.3). It
obtains the objects that the goal links to as any requester would, for example by `fetch`. It
then responds with a ruling, whose `verdict` is:

- `valid`, if the opening succeeds and the checker accepts the construction; and
- `invalid`, if the opening fails or the checker rejects the construction.

An arbiter MAY respond with the reason `refused`, for example if it cannot obtain the objects
that the goal links to. It MUST NOT respond with a ruling whose verdict it has not established.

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

## 9. Logs

```cddl
terms = {
  "host": key,
  "reveal": duration,
  ? "clock": clock,
}

clock = "e0" / "e1" / "e2" / "e4" / "e5" / "e6" / "e7" / "e8" / "e9"

entry = {
  "type": "exchange/v1:entry",
  "time": uint,
  "body": bstr,
  ? "prev": hash,
}
```

A **log** is a sequence of entries, kept by its host. The **position** of an entry is the number
of entries before it. The **hash** of an entry is the SHA-256 digest [FIPS180-4] of its encoding
in the profile of [CORE], Section 2, encoded as a hash ([CORE], Section 3.2). The **name** of a
log is the hash of its first entry.

`time`
: The host's time when it appended the entry: a count of the quantum of the log's clock since
  1970-01-01T00:00:00Z, not counting leap seconds.

`body`
: In the first entry, the encoding of the log's terms, which MUST match the rule `terms`. In every
  other entry, the encoding of the envelope of a call that the host received (Section 9.1).

`prev`
: The hash of the entry before. It MUST be absent in the first entry, and present in every other.

The terms of a log are:

`host`
: The host's key ([SIGNED], Section 2).

`reveal`
: The **reveal deadline**: the longest time, in the quantum of the log's clock, from a commit to
  its reveal (Section 10.1). It is the same for every answer on the log.

`clock`
: Optional. The quantum of the log's clock: `e<b>` is 10^-b seconds, as `e<k>` is 10^-k of a
  currency in a unit of money ([BUDGET], Section 3.2). If absent, the quantum is 10^-3 seconds,
  the millisecond of `timeout_ms` [DEADLINE]. Terms MUST NOT state `e3`, so that each log's terms
  have one encoding.

Every time and every duration of a log, and of the bounties posted on it, counts the quantum of
that log's clock.

### 9.1. Appending

A host appends an entry for each of the following calls that it accepts, and for no other
message:

- an offer of a bounty (Section 3) whose `log` is the log's name; and
- an `exchange/v1:commit`, an `exchange/v1:reveal` (Section 10) or an `exchange/v1:head`
  (Section 9.3) whose `log` is the log's name.

To accept a call, a host MUST append an entry whose `body` is the encoding of the call's
envelope as it received it, whose `prev` is the hash of the last entry, and whose `time` is its
time on receipt of the call, which MUST NOT be less than the `time` of the last entry. It then
responds with that entry. `exchange/v1:entry` is a result of each of these calls ([CORE],
Section 6.5), and of no other.

The envelope of a response whose result is an entry MUST carry `signed/v1`, signed by the host's
key, and MUST list `signed/v1` in `required`.

A host MUST NOT append an entry that would make a reader reject the log (Section 9.2), and MUST
NOT remove or alter an entry. A host does not check a revealed construction. It MAY refuse any
call with the reason `refused`.

A requester MUST discard a response whose result is an entry if:

- the call it answers is not one of those above;
- the entry's `body` is not the encoding of that call's envelope; or
- the response's `signed/v1` signature does not verify ([SIGNED], Section 5).

Note: The entry is the host's signed statement of the time at which it received the call. A
sender that holds it can show a host that later publishes a log without it.

### 9.2. Reading

A party that reads a log MUST reject it if:

- an entry is not encoded in the profile of [CORE], Section 2, or does not match the rule `entry`;
- it has no entry, or its first entry has a `prev`, or a `body` that is not the encoding of terms;
- another entry's `prev` is not the hash of the entry before it;
- an entry's `time` is less than that of the entry before it; or
- the `body` of an entry other than the first is not the encoding of an envelope that conforms
  to [CORE] and to this document, and whose call is one that Section 9.1 lists for this log; that
  is an offer whose `signed/v1` signature does not verify, by the conditions 1 and 2 of [SIGNED],
  Section 5; or that is a head that does not verify against the entries before it (Section 9.3).

Section 9.4 specifies how a party reads a log from its host, and Section 12 how a host publishes
a log as a Git branch. Other ways are outside the scope of this document.

### 9.3. Heads

```cddl
head = {
  "type": "exchange/v1:head",
  "log": hash,
  "size": uint .ge 1,
  "entry": hash,
  "witness": key,
  "signature": signatures,
}
```

A **head** is a witness's signed statement that the log named `log` has at least `size` entries,
and that the hash of the entry at position `size` - 1 is `entry`. Since each entry names the one
before it, a head fixes every entry up to that position.

`witness`
: The witness's key ([SIGNED], Section 2).

`signature`
: The signatures of the head's signed bytes under `witness`, one by each of its public keys, as
  `signature` of [SIGNED], Section 2.

The **signed bytes** of a head are the concatenation of the 24-byte domain-separation prefix
consisting of the ASCII characters `cronch/exchange/v1/head` followed by one byte of value zero,
and the encoding, in the profile of [CORE], Section 2, of the head without `signature`. A witness
signs them as [SIGNED], Section 4, specifies for an envelope.

A head **verifies against** a sequence of entries if the hash of the first is `log`, the sequence
has at least `size` entries, the hash of the entry at position `size` - 1 is `entry`, and the
head's signatures verify under `witness`, by the conditions 1 and 2 of [SIGNED], Section 5,
applied to its signed bytes.

A witness MUST NOT sign a head unless it has read the log's first `size` entries (Section 9.2),
and every head that it has signed for that log verifies against them.

`exchange/v1:head` is a call ([CORE], Section 6.5), by which a witness sends its head to the
log's host. The host appends it (Section 9.1), so that a log carries its witnesses' signatures.

Two heads of one log that no sequence of entries verifies both of show that its host has shown
two logs. A party that holds a head, signed by a witness that it relies on, that does not verify
against the log that it reads MUST NOT rely on that log. Which witnesses a party relies on is
that party's choice.

Note: This is the role of the signed tree heads and the monitors of Certificate Transparency
[CT]. A log of this document has a chain where [CT] has a Merkle tree, so that an entry is shown
to be in a log by the entries from it to a head.

### 9.4. Reading by a Call

```cddl
read = {
  "type": "exchange/v1:read",
  "log": hash,
  "from": uint,
}

entries = {
  "type": "exchange/v1:entries",
  "log": hash,
  "from": uint,
  "entries": [* bstr],
}
```

`exchange/v1:read` is a call ([CORE], Section 6.5), by which a party asks a node for entries of
the log named `log`. It permits the result `exchange/v1:entries`, and a failure. It is not one of
the calls that a host appends (Section 9.1), so a read never changes a log. It is not required
to be signed.

`log`
: The name of the log.

`from`
: The position of the first entry asked for, or answered with.

`entries`
: The encodings of entries of the log, in the profile of [CORE], Section 2, in order of position
  from `from`.

A node that hosts the log named `log`, of n entries, MUST answer a read with `entries` whose `log`
and `from` are the read's, and whose `entries` are the encodings of the entries at positions
`from` to `from` + k - 1, for a k of its choice: at least 1 if `from` is less than n, and 0
otherwise. The envelope of the response MUST carry `signed/v1`, signed by the host's key, and
MUST list `signed/v1` in `required`.

A node that does not host the log MUST answer a read with the reason `refused`.

A reader MUST discard a response whose result is `exchange/v1:entries` if:

- the call it answers is not an `exchange/v1:read`;
- its `log` or its `from` is not the read's;
- its `from` is 0, and its `entries` are not empty and the hash of the first of them is not `log`;
  or
- the response's `signed/v1` signature does not verify ([SIGNED], Section 5), or is not by the
  key that is the `host` of the log's terms.

A reader reads a whole log by reading from 0, and then from `from` plus the number of entries in
the last answer, until an answer has no entries. It then reads the log as Section 9.2 specifies.

Note: A host may send fewer entries than it has, for example to keep a response small. A reader
learns the host's key from the terms in the entry at position 0. Two answers signed by a host
whose entries at one position differ show, as two heads do (Section 9.3), that the host has shown
two logs.

## 10. Answers

```cddl
commit = {
  "type": "exchange/v1:commit",
  "log": hash,
  "digest": hash,
}

reveal = {
  "type": "exchange/v1:reveal",
  "log": hash,
  "party": party,
  "goal": hash,
  "construction": construction,
}
```

`exchange/v1:commit` and `exchange/v1:reveal` are calls ([CORE], Section 6.5), sent to the host
of the log named `log`. Each permits the result `exchange/v1:entry` (Section 9.1), and a failure.

The **digest of a reveal** is the SHA-256 digest of the encoding of the reveal, in the profile of
[CORE], Section 2, encoded as a hash.

`digest`
: The digest of the reveal that the sender of the commit will send.

`party`
: The party that is paid for the answer.

`goal`
: The content hash of the goal that the construction is for: the goal of an offer on the log, or
  a hole of another answer.

`construction`
: The construction, which may have holes ([CORE], Section 4.3).

Neither call is required to be signed. The digest covers `party` and `log`, so a commit can be
revealed only for the party, and on the log, that its sender chose.

### 10.1. The Answers of a Log

The **reveal of a commit** is the first reveal after it on the log whose digest is the commit's
`digest`. A commit is **void** if it has no reveal, or if the `time` of its reveal is more than
the reveal deadline (Section 9) after its own.

An **answer** is a commit that is not void, with its reveal. Its party, its goal and its
construction are those of the reveal. Its **time** is the `time` of the commit, its **order** is
the position of the commit, and it is **revealed** at the `time` of the reveal.

A sender SHOULD send a reveal only once it holds the host's entry for the commit.

Note: With a reveal deadline of 10, on this log, the answer to `H1` is Bo's, at 4. Eve could not
have committed before she saw the construction at 5, and Bo's commit cannot be revealed as Eve's,
since the digest covers the party.

| Time | Entry                                      |
| ---- | ------------------------------------------ |
| 4    | commit, by Bo                              |
| 5    | reveal: Bo, `H1`, a construction           |
| 5    | commit, by Eve                             |
| 6    | reveal: Eve, `H1`, the same construction   |

Note: Had Bo revealed at 15, his commit would be void, and the construction public. If Eve then
commits it at 16 and Bo again at 17, and both reveal in time, both are answers, and Eve's is the
earlier.

## 11. Payout

The payout of a bounty is a function of three things: the offer's entry on a log, the entries of
that log up to some entry, and, for each answer among them, the results of the offer's checkers
on it. This section defines it. The holder pays by it.

### 11.1. Acceptance

The **holes** of an answer are the holes of its construction: the goals that it links to ([CORE],
Section 4.3).

A checker of the offer **passes** an answer if the holder has signed a check receipt ([CORE],
Section 4.5) of that checker on the answer's construction against the answer's goal whose
`result` is `passed`, and none whose `result` is `failed`. A `passed` result states that the
construction satisfies the goal, if it is complete, and satisfies it relative to its holes
([CORE], Section 7), otherwise. Only check receipts whose signatures verify ([SIGNED],
Section 10.3) and whose signer is a key of the holder are trusted here, and no other signer's
check receipts are, whoever signed them. A check run is read as a check receipt ([CORE],
Section 4.5), with its signatures verified as [SIGNED], Section 10.4, specifies.

An answer is **accepted** if the offer's `checkers` has a rule for the language of the answer's
goal, and:

- the rule is `any`, and at least one of its checkers passes the answer; or
- the rule is `all`, and every one of its checkers passes the answer.

An answer that is not accepted has no part in what follows. An answer to a goal in a language
that the offer has no rule for is therefore never accepted.

The holder MUST sign a check receipt for each result from which it computes a payout, whose
`construction`, `goal` and `checker` link to the answer's construction, the answer's goal and the
checker's program. A check receipt is an object, and is not an entry of the log. The holder MUST
supply each such check receipt in answer to `fetch` ([CORE], Section 6.2), and MUST list it in
answer to a `reuse/v1:receipts` call for its construction, goal and checker ([REUSE], Section 4),
from each node by which it answers calls.

Note: A party finds the holder's results on an answer by sending `reuse/v1:receipts` for the
answer's construction and goal and each checker of the offer's rule. How a party learns the keys and the
nodes of the holder, a decentralized identifier, is outside the scope of this document
(Section 1.1).

Note: A checker of an offer is a program, never a name. A requester that knows a checker by a
name that others may point at another program lists the program that the name stands for when it
writes the offer, and the bounty pays by that program for as long as it is open.

Note: This document has no rule for a listed checker that is found to be wrong while a bounty is
open. The offer pays as written. A requester that fears one wrong checker lists `all` of two that
were written independently.

Note: No rule of this section reads the language of a goal. A proof, a pure program and an
effectful program are paid alike.

### 11.2. Closing and Effort

An **opening** is a goal and the time from which it is open. The offer opens the goal of its
`solve`, the **root**, at the `time` of the offer's entry. Each accepted answer opens each of its
holes at the time at which the answer is revealed.

An accepted answer **counts** for an opening if its goal is the opening's goal, and its time is
not less than the opening's time.

An answer that counts for an opening **closes** at the latest of its own time and the times at
which the openings of its holes close. An opening closes when its **first answer** does: of the
answers that count for it and close, the one that closes earliest and, of those that close at the
same time, the one of least order. An answer does not close if the opening of one of its holes
does not, or if the goal of one of its holes is the goal of the opening that it counts for, or of
an opening above that one, up to the root.

The **paid answers** of a bounty are the first answer of the root's opening, and the first answer
of the opening of each hole of a paid answer. The bounty **closes** when the root's opening does.

Note: An answer with holes does not reserve its goal. Every answer to a goal races the others,
whole: the one whose holes are all closed first is paid, with the answers that closed them, and
no other answer to that goal is paid anything.

The **effort** of a paid answer is the sum, over each opening that it is the first answer of, of
its time less the opening's time. The effort of an answer whose party is the offer's `holder` is
zero.

Let P be the amount of the price, and E the sum of the efforts of the paid answers. If E is
zero, nothing is paid. Otherwise, a paid answer of effort e is paid the integer part of
P × e / E in the price's unit, and each unit of P that this leaves unpaid goes to one paid
answer more, taken in descending order of the remainder of P × e by E and, among equal
remainders, in ascending order of the answers' order. The payments sum to P.

### 11.3. Settlement

Let T be the `time` of the last entry read, D the reveal deadline, and X the time of the offer's
entry plus the offer's `expiry`, if it has one. The bounty is:

- **settled**, if it closes at a time C that is not more than X, and T is more than C + D. If E
  is not zero, each paid answer's party is paid as Section 11.2 specifies. If E is zero, the
  price goes back to the requester;
- **expired**, if it has an `expiry`, T is more than X + D, and it does not close at a time that
  is not more than X: the price goes back to the requester; and
- **open**, otherwise.

A holder MUST NOT pay or return the price of a bounty that is open.

Note: A commit at or before C may be revealed up to D later, and may then make another answer
the first. Once T is more than C + D, no later entry changes the paid answers or their efforts:
every reveal still to come is of a commit later than C.

A result that has been revealed is public, whether or not its bounty is paid. Nothing in this
document pays for its use by others.

### 11.4. Example

Note: This section is informative. Times count from the offer's entry. The price is 100 of
`budget/v1:iso4217_usd_e2`, the reveal deadline is 10, and each party reveals at the time of its
commit.

| Time | Entry                                                    |
| ---- | -------------------------------------------------------- |
| 0    | the offer, for the goal `G`                              |
| 1    | Cy's commit and reveal: for `G`, with holes `H1`, `H2`   |
| 4    | Bo's commit and reveal: for `H1`, complete               |
| 10   | Di's commit and reveal: for `H2`, complete               |
| 21   | any entry                                                |

`G` opens at 0, and `H1` and `H2` at 1. The bounty closes at 10, and is settled once an entry has
a time over 20:

| Answer    | Opened | Time | Effort | P × e / E | Paid |
| --------- | ------ | ---- | ------ | --------- | ---- |
| Cy, `G`   | 0      | 1    | 1      | 7 + 9/13  | 8    |
| Bo, `H1`  | 1      | 4    | 3      | 23 + 1/13 | 23   |
| Di, `H2`  | 1      | 10   | 9      | 69 + 3/13 | 69   |
| total     |        |      | 13     | 100       | 100  |

Had Cy revealed at 3, `H1` and `H2` would open at 3, and the efforts would be 1, 1 and 7. Had Fay
also answered `G` at 2, with one hole that Gus closed at 7, Fay's answer would close at 7, before
Cy's at 10: Fay and Gus would be paid 2 and 5 of 7, and Cy, Bo and Di nothing. Had the holder
answered `H1` at 4, Cy and Di would be paid 1 and 9 of 10. The vectors hold each of these logs.

Had Eve also answered `H1` at 2, with a construction that one checker, K, passes and another, A,
fails, the offer's rule would decide the payout. Under `{"all": [A, K]}`, Eve's answer is not
accepted, and the payments are those of the table. Under `{"any": [A, K]}`, it is accepted, and
is the first answer to `H1`: Cy, Eve and Di would be paid 9, 9 and 82, for efforts of 1, 1 and
9 of 11, and Bo nothing. The vectors hold both logs.

Note: A goal may be the root, or a hole, of more than one bounty on a log. One answer then counts
in each, from that bounty's own opening of the goal.

## 12. A Log as a Git Branch

A host MAY publish a log as a branch of a Git repository [GIT]. If it does:

- the branch's first commit has no parent, and every other commit on it has exactly one;
- the commit at distance n from the first adds one file to the tree of its parent, at the path
  that is n in decimal digits with no leading zero, whose content is the encoding of the entry
  at position n, and changes nothing else; and
- the host is the only writer of the branch, and never moves it to a commit that is not a
  descendant of the one it names.

A reader takes the entries from the files of the branch's latest commit, and reads the log as
Section 9.2 specifies. It MUST NOT take an entry's time, or anything else, from a commit's own
metadata.

Note: Git gives the publication, and the entries give the log. A commit's identifier already
fixes its history, but its time is whatever its author wrote, in seconds, and nothing in Git
keeps a host from showing two branches. The entries' `time`, their `prev`, and the witnesses'
heads supply these. A bounty's log can thus be a branch of the repository that holds its problem.

## 13. Failure Reason

This extension defines one failure reason ([CORE], Section 5.3):

`exchange/v1:evidence`
: The dispute's evidence does not establish an exchange that the arbiter can rule on
  (Section 8.1).

A failure with this reason MAY carry a `detail`, which, if present, MUST be UTF-8 text [RFC3629]
intended for people. A receiver MUST NOT act on its content. A receiver that does not implement
this extension treats the reason as `unsolved` ([CORE], Section 5.3).

## 14. Security Considerations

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

**Hosts are trusted for time.** The time of an entry is whatever its host writes. A host can
favour a party by the times and the order it gives, by delaying a call, or by refusing one. The
chain of entries and the witnesses' heads (Section 9.3) show a host that rewrites what it has
shown. They do not show one that misstates a time when it first appends an entry. A party that
does not trust a log's host should not answer on it.

**Reading.** A host may refuse a read, or answer with fewer entries than it has, and so withhold
the end of a log from a reader. A reader that holds a head of the log (Section 9.3), from a
witness that it relies on, knows a size that the log has reached, and the hash of the entry at
that size.

**Guessable answers.** A commit is the digest of a reveal (Section 10), which holds nothing
secret but the construction. A party that can guess the construction can confirm the guess
against the commit. It could as well have committed the guess itself, so it gains only the
knowledge that another party has it.

**Late reveals.** A reveal that comes after the log's reveal deadline discloses the construction
and earns nothing (Section 10.1). Any party may then commit it. A sender that misses the deadline
should commit again, and reveal in time.

**Stalling.** Effort is time (Section 11.2), so a party that holds an answer to a goal that no
one else is answering gains by committing later, at the expense of the other answers in the same
bounty. Only a rival's earlier commit prevents it. A requester that posts a bounty relies on
every open goal's being public, so that a rival can exist.

**Holders are trusted.** The holder holds the price, and signs the results that the payout is
computed from. It does not choose the checkers: the offer lists their programs (Section 3). A
payout is a function of the log and those results (Section 11), so a party that holds both can
show that a holder paid otherwise. A holder that signs a result that a checker did not return is
contradicted by anyone that runs that program on the same construction and goal, which are
public, and a payout that disagrees with the holder's own check receipts is shown wrong by the
bytes of those check receipts alone. This document gives no party the means to recover what it
is owed.

**Signatures of heads.** The domain-separation prefix of a head (Section 9.3) prevents its
signature from being valid as that of a ruling, a `signed/v1` signature or an `execution/v1`
receipt, and conversely.

## 15. References

### 15.1. Normative References

[BUDGET]
: "Cronch Federation Protocol: Budgets", version 1, `spec/budget-v1.md`.

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[DEADLINE]
: "Cronch Federation Protocol: Deadlines", version 1, `spec/deadline-v1.md`.

[REUSE]
: "Cronch Federation Protocol: Reuse of Equivalent Goals", version 1, `spec/reuse-v1.md`.

[SIGNED]
: "Cronch Federation Protocol: Signed Messages", version 1, `spec/signed-v1.md`.

[DID-CORE]
: Sporny, M., Longley, D., Sabadello, M., Reed, D., Steele, O., and C. Allen, "Decentralized
  Identifiers (DIDs) v1.0", W3C Recommendation, July 2022, <https://www.w3.org/TR/did-core/>.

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

### 15.2. Informative References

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

[CT]
: Laurie, B., Messeri, E., and R. Stradling, "Certificate Transparency Version 2.0", RFC 9162,
  December 2021, <https://www.rfc-editor.org/info/rfc9162>.

[FAIRSWAP]
: Dziembowski, S., Eckey, L., and S. Faust, "FairSwap: How to fairly exchange digital goods", ACM
  CCS 2018, <https://eprint.iacr.org/2018/740>.

[FUCHSBAUER19]
: Fuchsbauer, G., "WI Is Not Enough: Zero-Knowledge Contingent (Service) Payments Revisited", ACM
  CCS 2019, <https://doi.org/10.1145/3319535.3354234>.

[GIT]
: "Git", <https://git-scm.com/docs>.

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
