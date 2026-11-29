# Cronch Federation Protocol: Signed Messages (`signed/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `signed/v1`, an extension to the core of the Cronch federation protocol
by which the sender of a message signs it with an Ed25519 key. The signature covers every byte of
the envelope other than the signature itself, under a domain-separation prefix. A receiver that
verifies it learns that the message was sent, unaltered, by a holder of the private key
corresponding to the public key the message carries. A signer may also name the key of the
receiver it intends, so that the message cannot be replayed to any other.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

Core messages are not authenticated ([CORE], Section 5.1). No requirement of the core depends on
the identity of a sender, but nodes that bill, rate-limit, or track reputation need to attribute
messages to their senders. This extension provides that attribution, in the form of a signature
over the envelope by the sender's key.

This extension authenticates a key, not a node. The association of keys with nodes, persons or
organizations, the distribution and revocation of keys, and the policies by which a node decides
which keys it accepts are outside the scope of this document.

`signed-v1.cddl`, which accompanies this document, defines the structure of the extension's data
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

Signer
: The sender of a signed message.

Public key, Private key
: An Ed25519 key pair [RFC8032]. The public key is carried in the message; the private key is
  held by the signer.

Audience
: The public key of the receiver for which a signed message is intended (Section 2).

Signed bytes
: The bytes over which the signature is computed (Section 3).

## 2. Extension Data

```cddl
signed = {
  "key": public-key,
  ? "audience": public-key,
  "signature": signature,
}

public-key = bstr .size 32
signature = bstr .size 64
```

The data of the extension is the byte string under the key `signed/v1` in an envelope's `ext` or
`critical` ([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE],
Section 2, and MUST match the rule `signed` of `signed-v1.cddl`.

`key`
: The signer's Ed25519 public key, in the 32-byte encoding of [RFC8032], Section 5.1.5.

`audience`
: Optional. The public key of the intended receiver, in the same encoding as `key`. A message
  without `audience` is intended for any receiver.

`signature`
: The Ed25519 signature [RFC8032], Section 5.1.6, of the signed bytes (Section 3) under `key`: the
  32-byte encoding of the point R, followed by the 32-byte little-endian encoding of the integer
  S.

The map is closed, as are the maps of the core ([CORE], Section 2.3): it MUST NOT contain any key
other than `key`, `audience` and `signature`.

The public key is the identifier of the signer. Its text representation, for use in logs, user
interfaces and configuration, is the string `ed25519:` followed by the 32 bytes of the key as 64
lowercase hexadecimal digits.

Note: The key is carried in full, rather than as a digest, because at 32 bytes it is no longer
than a hash ([CORE], Section 3.2), and because a receiver can then verify a message without
first obtaining the key.

## 3. Signed Bytes

Let D be the extension data (Section 2) without `signature`: a map of `key` and, if the signer
names an audience, `audience`. Let E be the envelope to be signed, as it will be sent, except that
the data of `signed/v1` is the encoding of D in the profile of [CORE], Section 2. E may contain
any other extension, and `signed/v1` may be advisory or critical in it.

The **signed bytes** of E are the concatenation of:

1. the 17-byte domain-separation prefix consisting of the ASCII [RFC20] characters
   `cronch/signed/v1` followed by one byte of value zero (in hexadecimal,
   `63 72 6f 6e 63 68 2f 73 69 67 6e 65 64 2f 76 31 00`); and
2. the encoding of E in the profile of [CORE], Section 2.

Equivalently, given a signed envelope as received, a receiver obtains E by removing the entry
`signature` from the map that `signed/v1` carries, and changing nothing else; in particular,
`signed/v1` stays in whichever of `ext` and `critical` held it. E is a valid envelope, and the
signature covers `key`, any `audience`, and every other byte of the message.

Note: The prefix ensures that a signature made for this extension cannot be valid as a signature
for any other purpose, and conversely, provided that other uses of the key do not sign messages
beginning with the same bytes. It cannot be mistaken for the start of an envelope, whose encoding
begins with a map header.

Note: Whether `signed/v1` is critical is covered by the signature, so that a third party cannot move
it between `ext` and `critical` without invalidating the signature. Together with the uniqueness of
strictly verified Ed25519 signatures (Section 5) and of encodings in the profile, this ensures that
no party other than the signer can produce a second envelope, with a different encoding and
therefore a different request hash, that carries a valid signature by the signer's key over the same
signed bytes.

## 4. Signing

To sign an envelope, a signer:

1. constructs the envelope E (Section 3), with every field and extension it is to carry, with
   its public key and any audience as the data D of `signed/v1`, and with `signed/v1`
   critical if the signer requires that a receiver verify the signature (Section 6);
2. computes the signed bytes of E (Section 3);
3. computes the Ed25519 signature of the signed bytes with its private key, as specified in
   [RFC8032], Section 5.1.6; and
4. adds the signature to D, under the key `signature`, so that `signed/v1` carries the extension
   data of Section 2.

Any change to the envelope after step 2 invalidates the signature.

A signer MUST use Ed25519 as specified in [RFC8032], and not the variants Ed25519ctx or Ed25519ph.

## 5. Verification

A receiver that implements this extension, on receiving a message that carries `signed/v1`, MUST
verify the signature after the checks of [CORE], Section 8, and before it processes the payload.
It MUST discard, without responding, the message if any of the following holds:

1. the extension data violates the encoding profile or does not match `signed-v1.cddl`;
2. decoding `key` as a point A, as specified in [RFC8032], Section 5.1.3, fails;
3. decoding the first 32 bytes of `signature` as a point R, as specified in [RFC8032],
   Section 5.1.3, fails;
4. the integer S, encoded in the last 32 bytes of `signature`, is not less than the order L of the
   base point;
5. A or R is of small order, that is, [8]A or [8]R is the neutral element; or
6. the equation [S]B = R + [k]A does not hold, where B is the base point and k is the SHA-512
   digest [FIPS180-4] of the concatenation of the encoding of R, `key` and the signed bytes,
   interpreted as a little-endian integer; or
7. the data carries `audience`, and `audience` is not a public key of the receiver.

The decoding of [RFC8032], Section 5.1.3, fails for an encoding whose y-coordinate is not less
than p, and for an encoding of x = 0 whose sign bit is set. A receiver MUST therefore reject a
non-canonical encoding of A or of R.

Equation 6 is the cofactorless form of the verification equation of [RFC8032], Section 5.1.7,
which that section permits. A receiver MUST NOT use the cofactored form, so that every conforming
receiver accepts exactly the same signatures.

A receiver MUST NOT treat a message whose signature does not verify as if it were unsigned.

If verification succeeds, the receiver may attribute the message to the holder of the private key
corresponding to `key`.

A receiver that verifies messages with more than one key of its own checks condition 7 against
each of them.

Note: Conditions 2 to 6 are those of the "strict" verification implemented by several Ed25519
libraries. Condition 5 excludes public keys for which a single signature is valid for many
messages, and, with conditions 2 to 4 and the cofactorless equation, ensures that a third party
cannot transform a valid signature into another valid signature for the same message.

## 6. Critical Use

A signer that makes `signed/v1` critical requires that the message be acted on only by a
receiver that verifies its signature. A receiver that does not implement this extension responds
to such a call with the reason `unsupported`, and discards any other such message ([CORE],
Section 5.2).

A signer SHOULD make `signed/v1` critical when the message has an effect, such as a charge
or a commitment, that the signer intends to be attributable to its key. A signer that names an
audience SHOULD make `signed/v1` critical, since a receiver that does not implement this
extension does not check the audience.

## 7. Requiring Signatures

A responder MAY require that a call be signed, or signed by a key that it accepts. It MAY respond
to a call that does not satisfy its requirement with a failure with the reason
`signed/v1:required` ([CORE], Section 5.3):

`signed/v1:required`
: The responder requires the call to be signed by a key that it accepts, and the call is not.

A failure with this reason MUST NOT carry a `detail`.

A receiver that does not implement this extension treats the reason as `unsolved` ([CORE],
Section 5.3).

## 8. Responses

The request hash of a call is the SHA-256 digest of the call's encoding ([CORE], Section 6), which
includes its `signed/v1` data. A response names the request hash in its `request`. A signed
response therefore commits, under the responder's key, to the exact call that it answers,
including the requester's key and signature.

A response is signed, if at all, with the responder's own key, by the procedure of Section 4. It
carries no signature by the requester, and its signature is independent of the signature of the
call. A responder that signs a response to a signed call SHOULD name the call's `key` as the
response's `audience`.

A requester MAY require that a response be signed, or signed by a particular key, such as the key
of the node to which it sent the call. A requester that does so MUST discard a response that does
not satisfy its requirement, in addition to the responses that [CORE], Section 6.3 requires it to
discard.

A responder MAY sign a response to an unsigned call, and MAY leave unsigned a response to a signed
call.

## 9. Algorithm Agility

This version of the extension permits only Ed25519. A different signature algorithm requires a
new major version of the extension, with its own namespace, in the same way that a change of hash
algorithm requires a new version of the core ([CORE], Section 3.4).

## 10. Security Considerations

**Authentication of keys, not of nodes.** A valid signature shows that the message was produced
by a holder of the private key. It does not show who that holder is. Nodes establish which keys
they accept by means outside the scope of this document.

**Correctness is unaffected.** A signature does not make a construction correct. A receiver
checks every construction it relies on, whether or not it is signed ([CORE], Section 6.3).

**Replay.** A signature does not identify the time at which a message was sent, and identifies
its intended receiver only if the message names an audience. Any party that observes a signed
message may send it again: to the same node, and, unless it names an audience, to any other. A
responder that bills or rate-limits by key SHOULD treat calls with the same request hash as a
single call. Because the nonce of each call is chosen anew ([CORE], Section 5.1), distinct calls
have distinct request hashes. This version of the extension carries no timestamp, so a responder
that deduplicates by request hash must remember the hashes it has seen for as long as it accepts
the key.

**Removal of signatures.** Any party that observes a signed message can remove its `signed/v1`
data, from whichever of `ext` and `critical` holds it, and obtain a valid unsigned message.
A receiver that requires authentication therefore requires signatures (Section 7), rather than
verifying them only where they are present.

**Private keys.** The security of this extension depends on the secrecy of private keys. A
private key that is compromised allows any party to sign messages that are attributed to the
corresponding public key.

**Key reuse.** A private key used for this extension SHOULD NOT be used for any other purpose.
The domain-separation prefix (Section 3) prevents a signature from being valid in another
protocol only if that protocol does not sign messages beginning with the same bytes.

**Disclosure.** The public key in a signed message identifies its signer to every party that
observes the message, and allows the messages of one signer to be linked.

## 11. References

### 11.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[RFC20]
: Cerf, V., "ASCII format for network interchange", STD 80, RFC 20, October 1969,
  <https://www.rfc-editor.org/info/rfc20>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC8032]
: Josefsson, S. and I. Liusvaara, "Edwards-Curve Digital Signature Algorithm (EdDSA)", RFC 8032,
  January 2017, <https://www.rfc-editor.org/info/rfc8032>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.
