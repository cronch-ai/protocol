# Cronch Federation Protocol: Execution of Effects (`execution/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `execution/v1`, an extension to the core of the Cronch federation protocol
by which a node asks an **executor** to perform an operation in the world: one operation of an
**effect signature**, a definition that declares the operations and the types of their arguments
and responses. The call carries a capability, which authorizes it, and an idempotency key, which
prevents it from being performed twice. The executor answers with a **receipt**, a statement that
it signs with its own key, so that the receipt remains verifiable apart from the message that
carried it.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

No core message causes a node to act in the world ([CORE], Section 1.4). An effectful program is
a term whose value is a plan of operations over an effect signature; it is a construction, and is
solved and checked by the core like any other. This extension defines the separate step of
performing an operation of such a plan.

Unlike `solve`, the result of an operation cannot be checked, repeating it repeats its effect, and
it requires authority. A `perform` call is therefore sent only to an executor chosen by the party
on whose behalf it is made, carries a capability and an idempotency key, and is answered with a
receipt, which is an attestation rather than a checked result.

The following are outside the scope of this document: the languages in which effect signatures
are written; the format of capabilities and the means by which they are granted and attenuated;
the execution of whole plans; and the association of executors' keys with executors.

`execution-v1.cddl`, which accompanies this document, defines the structure of the extension's
call and result in CDDL [RFC8610]. It is normative, together with the requirements in this
document that CDDL cannot express. It refers to the rule `hash` of `core.cddl`, and to the rules
`public-key` and `signature` of `signed-v1.cddl`, which it repeats.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and in [SIGNED], Section 1.3, and
the following:

Principal
: The party on whose behalf an operation is performed.

Executor
: A node that performs operations in the world in answer to `perform` (Section 3).

Effect signature
: A definition ([CORE], Section 4.3) that declares operations, with the types of their arguments
  and responses (Section 2).

Capability
: Bytes that authorize an executor to perform an operation on behalf of a principal.

Receipt
: An executor's signed statement that it performed an operation (Section 4).

## 2. Effect Signatures

An effect signature is a definition whose `spec_lang` identifies an effect-signature language.
Its body declares a set of operations, each with a name and with the types of its arguments and
its response, in the encoding that the language defines. The language also defines the encoding
of each operation's arguments and response as bytes, and MAY define an effect model with which
checkers reason about plans.

An effect signature is identified by its content hash. Two nodes refer to the same operations
exactly when they refer to the same effect signature. An executor implements a set of effect
signatures, and the means by which it declares them is outside the scope of this document.

## 3. Perform

```cddl
perform = {
  "type": "execution/v1:perform",
  "effect_signature": hash,
  "operation": tstr .ne "",
  "args": bstr,
  "capability": bstr,
  "idempotency_key": bstr .size (16..64),
}
```

`execution/v1:perform` is a call ([CORE], Section 6.5). It requests that the receiver, as an
executor, perform one operation. It permits the result `execution/v1:receipt` (Section 4), and a
failure (Section 6).

`effect_signature`
: The content hash of the effect signature that declares the operation.

`operation`
: The name of the operation, as the effect signature declares it.

`args`
: The operation's arguments, in the encoding that the effect signature's language defines.

`capability`
: The authority for the operation, in a format that the executor defines. It SHOULD authorize no
  more than this operation, or the plan of which it is a part.

`idempotency_key`
: 16 to 64 bytes that identify the operation to the executor (Section 5). A requester SHOULD use 16
  or more bytes from a cryptographically secure random number generator.

The envelope of a `perform` MUST carry `signed/v1` [SIGNED], and `signed/v1` MUST be required in it.
A receiver that implements this extension MUST discard, without responding, a message whose call or
result has a `type` qualified by `execution/v1` and does not match the rules of this document, and a
`perform` in whose envelope `signed/v1` is not required. It verifies the signature as [SIGNED],
Section 5, requires.

A requester SHOULD send `perform` only to an executor that the principal has chosen, and SHOULD
name that executor's key as the `audience` of its signature. A node that receives a `perform` that
it will not itself perform SHOULD NOT send it to another node.

### 3.1. Subcontracting

An executor MAY perform an operation by **subcontracting** it: by sending, as a requester, a
`perform` of its own to another executor, and relying on that executor's receipt. Its `perform` is
a new call, not the one it received: it is signed with its own key and names the other executor as
its `audience`, and carries a capability that authorizes it, and an idempotency key of its own. The
other executor answers it, and it answers the original requester with its own receipt, which MAY
carry the receipts it relied on in `subcontracts` (Section 4).

An executor that subcontracts an operation SHOULD send each of its own `perform`s for that operation
with the same `idempotency_key` each time it performs the operation again under Section 5, so that
the operation is performed at most once by every executor that takes part.

The capability of the `perform` it received authorizes the executor, not any other. Which
executors, if any, it may subcontract to is part of what that capability permits, in its format.

Note: A principal whose grant names a registry node as the executor of an operation need not know
which executor will perform it. If the principal's requester sends `perform` P to registry R, R
chooses an executor E, and sends E its own `perform` P2, signed by R. E answers R with a receipt
whose `request` is the request hash of P2, and R answers the requester with a receipt whose
`request` is the request hash of P, signed by R, with E's receipt in `subcontracts`.

## 4. Receipts

```cddl
receipt = {
  "type": "execution/v1:receipt",
  "request": hash,
  "response": bstr,
  "executor": public-key,
  "performed_at_ms": uint,
  ? "attestation": bstr .ne h'',
  ? "subcontracts": [+ receipt],
  "signature": signature,
}
```

`request`
: The request hash ([CORE], Section 6) of the `perform` that caused the operation to be performed.

`response`
: The operation's response, in the encoding that the effect signature's language defines. An
  error that the operation reports, such as a failure of a remote service, is a response.

`executor`
: The executor's Ed25519 public key, encoded as in [SIGNED], Section 2.

`performed_at_ms`
: The time at which the executor performed the operation, in milliseconds since 1970-01-01T00:00:00Z,
  not counting leap seconds, by the executor's clock.

`attestation`
: Optional. Evidence about the executor, such as a remote attestation of the software that
  performed the operation, in a format that this document does not define. It MUST NOT be empty.

`subcontracts`
: Optional. The receipts of the operations that the executor subcontracted in performing this one
  (Section 3.1), each as it was received. It MUST NOT be empty.

`signature`
: The Ed25519 signature [RFC8032] of the receipt's signed bytes under `executor`, encoded as in
  [SIGNED], Section 2.

The **signed bytes** of a receipt are the concatenation of the 28-byte domain-separation prefix
consisting of the ASCII characters `cronch/execution/v1/receipt` followed by one byte of value
zero, and the encoding, in the profile of [CORE], Section 2, of the receipt without `signature`.
An executor signs them as [SIGNED], Section 4, specifies for an envelope.

A requester MUST discard a response whose result is a receipt if:

- the response does not answer a `perform` ([CORE], Section 6.3);
- the receipt's `request` is neither the request hash of the `perform` it answers nor that of an
  earlier `perform` that the requester sent with the same `idempotency_key` (Section 5); or
- the receipt's signature does not verify under `executor`, by the conditions 2 to 6 of
  [SIGNED], Section 5, applied to the receipt's signed bytes; or
- the signature of a receipt in its `subcontracts`, or in theirs, does not verify in the same way
  under that receipt's own `executor`.

The requester cannot check the `request` of a receipt in `subcontracts`, since it did not see the
`perform` that it answers.

A requester SHOULD also confirm that `executor` is the key of the executor to which it sent the
`perform`.

A receipt is an attestation: it shows that the holder of the executor's key states that it
performed the operation, and with what response. It is not a checked result. A receipt is not an
object, has no content hash, and is not supplied in answer to `fetch`. Its signature is
independent of any `signed/v1` signature of the response that carries it, so that a receipt may be
kept, and shown to others, apart from that response.

Note: `performed_at_ms` is the only absolute time in the protocol. No requirement of this document
depends on it. An executor SHOULD keep its clock synchronized with Coordinated Universal Time.

## 5. Idempotency

An executor that implements this extension:

- SHOULD perform the operation of a given `idempotency_key`, from a given signer, at most once;
- SHOULD answer a `perform` whose `idempotency_key` and signer are those of an operation it has
  already performed, and whose other fields are the same, with the receipt of that operation,
  without performing it again; and
- SHOULD answer a `perform` whose `idempotency_key` and signer are those of an earlier `perform`,
  and whose other fields differ, with the reason `execution/v1:conflict` (Section 6), without
  performing it.

A requester that does not receive a response to a `perform` SHOULD send it again, either as the
same envelope or as a new `perform` with the same `idempotency_key` and fields, and SHOULD NOT
otherwise send a second `perform` for the same operation.

## 6. Failures

A failure in answer to a `perform` states that the executor has not performed the operation. An
executor SHOULD respond with a failure only if it has not performed it. It responds with:

`execution/v1:denied`
: The capability does not authorize the operation.

`execution/v1:unsupported`
: The executor does not implement the operation, or the effect signature.

`execution/v1:conflict`
: The `idempotency_key` is that of an earlier `perform` with different fields (Section 5).

`refused`
: The executor declines to perform the operation, for any other reason.

A failure with a reason of this extension MAY carry a `detail`, which, if present, MUST be UTF-8
text [RFC3629] intended for people. A receiver MUST NOT act on its content. A receiver that does
not implement this extension treats each reason as `unsolved` ([CORE], Section 5.3).

A requester MUST NOT treat a failure as proof that the operation was not performed, since it
cannot verify the executor's statement.

## 7. Security Considerations

**Executors are trusted.** An executor is trusted to act faithfully under its capabilities, and to
implement the operations it performs as their effect signature declares. A proof about a plan
quantifies over every response that the effect signature permits, so an executor that reports a
false response cannot cause a plan to violate its specification, but it can act incorrectly in
the world. This is why receipts are attested rather than checked.

**Misdirection.** A `perform` sent to a node other than the principal's executor may disclose its
arguments and capability, and may be performed by that node. This is why a `perform` is sent only
to a chosen executor, named as the audience of its signature, and is not forwarded (Section 3).

**Capabilities.** A capability that authorizes more than one operation allows its holder to
perform the others. Capabilities SHOULD be attenuated to the operation or plan they authorize, and
SHOULD expire.

**Replay.** A `perform` that is replayed carries an `idempotency_key` that its executor has seen,
and is answered with the original receipt rather than performed again (Section 5). An executor
that forgets keys, for example after a period of its choosing, is exposed to replay of calls older
than that period; capabilities that expire limit this exposure.

**Receipt keys.** A receipt is attributable to the holder of the executor's private key. The
domain-separation prefix (Section 4) prevents a receipt's signature from being valid as a
`signed/v1` signature, and conversely.

**Subcontracting.** An executor that subcontracts an operation is trusted for it as if it had
performed it itself, and discloses the operation's arguments to the executor it subcontracts to.
The receipts in `subcontracts` show which executors it states that it relied on, and what they
responded, but not that their operations were those that the requester asked for.

**Disclosure.** A receipt discloses the operation's response, and its time, to any party to which
it is shown.

## 8. References

### 8.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[SIGNED]
: "Cronch Federation Protocol: Signed Messages", version 1, `spec/signed-v1.md`.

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
