# Cronch Federation Protocol: Signed Messages (`signed/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `signed/v1`, an extension to the core of the Cronch federation protocol
by which the sender of a message signs it with a key: a public key of Ed25519, of ML-DSA-65, or of
both, each of which signs. The signatures cover every byte of the envelope other than the
signatures themselves, under a domain-separation prefix. A receiver that verifies them learns that
the message was sent, unaltered, by a holder of the private keys corresponding to the key the
message carries. A key of both algorithms remains unforgeable while either algorithm is, so that a
message signed with it remains attributable after a quantum computer breaks Ed25519. A signer may
also name the key of the receiver it intends, so that the message cannot be replayed to any
other. The same keys sign check receipts and tools, which stay signed in whatever message carries
them.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

Core messages are not authenticated ([CORE], Section 5.1). No requirement of the core depends on
the identity of a sender, but nodes that bill, rate-limit, or track reputation need to attribute
messages to their senders. This extension provides that attribution, in the form of a signature
over the envelope by the sender's key.

A check receipt ([CORE], Section 4.5) is an object, and outlives the message that carries it.
Section 10 specifies its signatures, which are by the same keys and algorithms, and are
independent of any signature of an envelope.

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
: The sender of a signed message, or the node that signed a check receipt (Section 10).

Algorithm
: A signature algorithm of the table of Section 2: Ed25519 [RFC8032] or ML-DSA-65 [FIPS204].

Public key, Private key
: A key pair of one algorithm. The public key is carried in the message; the private key is held
  by the signer.

Key
: A public key of each of one or more algorithms, by algorithm (Section 2). The key, not any one
  of its public keys, identifies the signer.

Audience
: The key of the receiver for which a signed message is intended (Section 2).

Signed bytes
: The bytes over which the signatures are computed (Section 3).

## 2. Extension Data

```cddl
signed = {
  "key": key,
  ? "audience": key,
  "signature": signatures,
}

key = {
  "Ed25519": bstr .size 32,
  ? "ML-DSA-65": bstr .size 1952,
} / {
  "ML-DSA-65": bstr .size 1952,
}

signatures = {
  "Ed25519": bstr .size 64,
  ? "ML-DSA-65": bstr .size 3309,
} / {
  "ML-DSA-65": bstr .size 3309,
}
```

The data of the extension is the byte string under the key `signed/v1` in an envelope's `ext`
([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE],
Section 2, and MUST match the rule `signed` of `signed-v1.cddl`. In addition, `signature` MUST
have the same map keys as `key`.

| Algorithm | Public key                                    | Signature                                      |
| --------- | --------------------------------------------- | ---------------------------------------------- |
| Ed25519   | 32 bytes, [RFC8032], Section 5.1.5            | 64 bytes, [RFC8032], Section 5.1.6             |
| ML-DSA-65 | 1952 bytes, pkEncode, [FIPS204], Algorithm 22 | 3309 bytes, sigEncode, [FIPS204], Algorithm 26 |

Each map key of `key` and `signature` is the name of an algorithm in the IANA "JSON Web Signature
and Encryption Algorithms" registry: `Ed25519` ([RFC9864],
[Section 2.2](https://www.rfc-editor.org/rfc/rfc9864#section-2.2)) and `ML-DSA-65` ([RFC9964],
[Section 8.1.4.2](https://www.rfc-editor.org/rfc/rfc9964#section-8.1.4.2)). Its value is the
encoding of the public key or the signature of that algorithm.

`key`
: The signer's key.

`audience`
: Optional. The key of the intended receiver. A message without `audience` is intended for any
  receiver.

`signature`
: The signatures of the signed bytes (Section 3), one by each public key of `key`, under the same
  algorithm name.

The map is closed, as are the maps of the core ([CORE], Section 2.3): it MUST NOT contain any key
other than `key`, `audience` and `signature`.

The key is the identifier of the signer. Two keys are the same only if their encodings are equal,
so `{"Ed25519": A}` and `{"Ed25519": A, "ML-DSA-65": M}` identify different signers, though both
contain the Ed25519 public key A. The text representation of a key, for use in logs, user
interfaces and configuration, is its encoding in the profile of [CORE], Section 2, as lowercase
hexadecimal digits.

A signer SHOULD use a key of both algorithms.

Note: A key of Ed25519 alone is forgeable by a party with a quantum computer large enough to break
Ed25519 [NIST-IR-8547], and a key of ML-DSA-65 alone by a party that breaks ML-DSA-65, which is
younger. A key of both is unforgeable while either algorithm is (Section 12).

Note: Each public key is carried in full, rather than as a digest, so that a receiver can verify a
message without first obtaining the key.

## 3. Signed Bytes

Let D be the extension data (Section 2) without `signature`: a map of `key` and, if the signer
names an audience, `audience`. Let E be the envelope to be signed, as it will be sent, except that
the data of `signed/v1` is the encoding of D in the profile of [CORE], Section 2. E may contain
any other extension, and `signed/v1` may be advisory or required in it.

The **signed bytes** of E are the concatenation of:

1. the 17-byte domain-separation prefix consisting of the ASCII [RFC20] characters
   `cronch/signed/v1` followed by one byte of value zero (in hexadecimal,
   `63 72 6f 6e 63 68 2f 73 69 67 6e 65 64 2f 76 31 00`); and
2. the encoding of E in the profile of [CORE], Section 2.

Equivalently, given a signed envelope as received, a receiver obtains E by removing the entry
`signature` from the map that `signed/v1` carries, and changing nothing else; in particular,
`required` is unchanged. E is a valid envelope, and each signature covers all of `key`, any
`audience`, and every other byte of the message.

Every public key of `key` signs the same signed bytes, which contain the whole of `key`. A party
that removes a public key from `key`, together with its signature, therefore changes the signed
bytes of the signatures that remain, which then do not verify. The whole key is the artifact of
weak non-separability in the message ([RFC9955],
[Section 1.3.3](https://www.rfc-editor.org/rfc/rfc9955#section-1.3.3)).

Note: The prefix ensures that a signature made for this extension cannot be valid as a signature
for any other purpose, and conversely, provided that other uses of the key do not sign messages
beginning with the same bytes. It cannot be mistaken for the start of an envelope, whose encoding
begins with a map header.

Note: Whether `signed/v1` is required is covered by the signatures, as is every other
requirement, so that a third party cannot add or remove a requirement without invalidating them.
Together with the uniqueness of strictly verified Ed25519 signatures (Section 5.1), the strong
unforgeability of ML-DSA ([FIPS204], Section 3.1), and the uniqueness of encodings in the profile,
this ensures that no party other than the signer can produce a second envelope, with a different
encoding and therefore a different request hash, that carries valid signatures by the signer's key
over the same signed bytes.

## 4. Signing

To sign an envelope, a signer:

1. constructs the envelope E (Section 3), with every field and extension it is to carry, with
   its key and any audience as the data D of `signed/v1`, and with `signed/v1`
   required if the signer requires that a receiver verify the signature (Section 6);
2. computes the signed bytes of E (Section 3);
3. computes, for each public key of its key, the signature of the signed bytes with the
   corresponding private key; and
4. adds the signatures to D, under the key `signature`, each under the name of its algorithm, so
   that `signed/v1` carries the extension data of Section 2.

Any change to the envelope after step 2 invalidates the signatures.

An Ed25519 signature is computed as specified in [RFC8032], Section 5.1.6. A signer MUST use
Ed25519, and not the variants Ed25519ctx or Ed25519ph.

An ML-DSA-65 signature is computed by ML-DSA.Sign ([FIPS204], Algorithm 2) with the signed bytes as
the message M and the empty context string ctx, as [RFC9964],
[Section 5](https://www.rfc-editor.org/rfc/rfc9964#section-5) requires. A signer MUST NOT use
HashML-DSA ([FIPS204], Section 5.4). It MAY use the hedged or the deterministic variant
([FIPS204], Section 3.4); a receiver cannot tell them apart.

## 5. Verification

A receiver that implements this extension, on receiving a message that carries `signed/v1`, MUST
verify the signatures after the checks of [CORE], Section 8, and before it processes the payload.
It MUST discard, without responding, the message if any of the following holds:

1. the extension data violates the encoding profile, does not match `signed-v1.cddl`, or
   `signature` does not have the same map keys as `key` (Section 2);
2. any signature does not verify under its public key, by Section 5.1 for Ed25519 and Section 5.2
   for ML-DSA-65; or
3. the data carries `audience`, and `audience` is not a key of the receiver.

The signed bytes are valid under the key only if every signature verifies, as [RFC10073],
[Section 3.3](https://www.rfc-editor.org/rfc/rfc10073#section-3.3), requires of a composite
signature. A receiver MUST NOT accept a message whose signatures verify only in part.

A receiver MUST NOT treat a message whose signatures do not verify as if it were unsigned.

If verification succeeds, the receiver may attribute the message to the holder of the private keys
corresponding to `key`.

A receiver that verifies messages with more than one key of its own checks condition 3 against
each of them.

### 5.1. Ed25519

An Ed25519 signature does not verify under the public key `pub` if any of the following holds:

1. decoding `pub` as a point A, as specified in [RFC8032], Section 5.1.3, fails;
2. decoding the first 32 bytes of the signature as a point R, as specified in [RFC8032],
   Section 5.1.3, fails;
3. the integer S, encoded in the last 32 bytes of the signature, is not less than the order L of
   the base point;
4. A or R is of small order, that is, [8]A or [8]R is the neutral element; or
5. the equation [S]B = R + [k]A does not hold, where B is the base point and k is the SHA-512
   digest [FIPS180-4] of the concatenation of the encoding of R, `pub` and the signed bytes,
   interpreted as a little-endian integer.

The decoding of [RFC8032], Section 5.1.3, fails for an encoding whose y-coordinate is not less
than p, and for an encoding of x = 0 whose sign bit is set. A receiver MUST therefore reject a
non-canonical encoding of A or of R.

Equation 5 is the cofactorless form of the verification equation of [RFC8032], Section 5.1.7,
which that section permits. A receiver MUST NOT use the cofactored form, so that every conforming
receiver accepts exactly the same signatures.

Note: Conditions 1 to 5 are those of the "strict" verification implemented by several Ed25519
libraries. Condition 4 excludes public keys for which a single signature is valid for many
messages, and, with conditions 1 to 3 and the cofactorless equation, ensures that a third party
cannot transform a valid signature into another valid signature for the same message.

### 5.2. ML-DSA-65

An ML-DSA-65 signature does not verify under the public key `pub` if ML-DSA.Verify ([FIPS204],
Algorithm 3) returns false for the public key `pub`, the signed bytes as the message M, the
signature, and the empty context string ctx. This includes a signature whose hint fails to decode
(sigDecode, [FIPS204], Algorithm 27).

## 6. Required Use

A signer that requires `signed/v1` requires that the message be acted on only by a
receiver that verifies its signature. A receiver that does not implement this extension responds
to such a call with the reason `unsupported`, and discards any other such message ([CORE],
Section 5.2).

A signer SHOULD require `signed/v1` when the message has an effect, such as a charge
or a commitment, that the signer intends to be attributable to its key. A signer that names an
audience SHOULD require `signed/v1`, since a receiver that does not implement this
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

This version of the extension permits only the algorithms of the table of Section 2. Another
algorithm requires a new major version of the extension, with its own namespace, in the same way
that a change of hash algorithm requires a new version of the core ([CORE], Section 3.4).

Note: A node moves off an algorithm by accepting only keys that contain another. Once a quantum
computer threatens Ed25519, a node that accepts the key `{"Ed25519": A, "ML-DSA-65": M}` continues
to accept it, since forging it requires forging M as well, and stops accepting the key
`{"Ed25519": A}`.

## 10. Check Receipts

```cddl
check-receipt-signed = {
  "key": key,
  "signature": signatures,
}
```

The `signed` of a check receipt ([CORE], Section 4.5) MUST be a single data item encoded in the
profile of [CORE], Section 2, and MUST match the rule `check-receipt-signed` of `signed-v1.cddl`.
In addition, `signature` MUST have the same map keys as `key`.

`key`
: The signer's key (Section 2).

`signature`
: The signatures of the check receipt's signed bytes (Section 10.1), one by each public key of
  `key`,
  under the same algorithm name.

Note: This is the extension data of Section 2 without `audience`. A check receipt is for every
node.

### 10.1. Signed Bytes

Let D be the map with the one entry `key`. Let R be the check receipt to be signed, except that
its `signed` is the encoding of D in the profile of [CORE], Section 2.

The **signed bytes** of the check receipt are the concatenation of:

1. the 24-byte domain-separation prefix consisting of the ASCII [RFC20] characters
   `cronch/check-receipt/v1` followed by one byte of value zero (in hexadecimal,
   `63 72 6f 6e 63 68 2f 63 68 65 63 6b 2d 72 65 63 65 69 70 74 2f 76 31 00`); and
2. the encoding of R in the profile of [CORE], Section 2.

Equivalently, given a check receipt, a node obtains R by removing the entry `signature` from the
map that `signed` holds, and changing nothing else. Each signature covers the whole key, and the
check receipt's `construction`, `goal`, `checker` and `result`.

### 10.2. Signing

A signer computes the signed bytes of the check receipt (Section 10.1), and, for each public key of
its key, the signature of the signed bytes with the corresponding private key, by the algorithms
and variants that Section 4 requires for an envelope.

### 10.3. Verification

The signatures of a check receipt **verify** if, and only if:

1. its `signed` conforms to this section; and
2. every signature verifies under its public key, by Section 5.1 for Ed25519 and Section 5.2 for
   ML-DSA-65, with the signed bytes of Section 10.1.

Signatures that verify only in part do not verify. If they verify, a node may attribute the check
receipt to the holder of the private keys corresponding to `key`, and may trust it ([CORE],
Section 4.5).

### 10.4. Check Runs

A check run ([CORE], Section 4.5) is read, not signed. Its `signed` is as a check receipt's
(Section 10). Its signed bytes are as a check receipt's (Section 10.1), with R the check run
rather than a check receipt, and with the 20-byte domain-separation prefix consisting of the ASCII
[RFC20] characters `cronch/check-run/v1` followed by one byte of value zero (in hexadecimal,
`63 72 6f 6e 63 68 2f 63 68 65 63 6b 2d 72 75 6e 2f 76 31 00`). Its signatures verify if, and
only if, they verify as Section 10.3 says for a check receipt, with these signed bytes.

A signer MUST NOT sign a check run. A node MUST NOT verify a check receipt with these signed
bytes, nor a check run with those of Section 10.1.

## 11. Tools

The `signed` of a tool ([CORE], Section 4.6) is as the `signed` of a check receipt (Section 10):
it MUST match the rule `check-receipt-signed` of `signed-v1.cddl`, and `signature` MUST have the
same map keys as `key`.

### 11.1. Signed Bytes

Let D be the map with the one entry `key`. Let R be the tool to be signed, except that its
`signed` is the encoding of D in the profile of [CORE], Section 2.

The **signed bytes** of the tool are the concatenation of:

1. the 15-byte domain-separation prefix consisting of the ASCII [RFC20] characters
   `cronch/tool/v1` followed by one byte of value zero (in hexadecimal,
   `63 72 6f 6e 63 68 2f 74 6f 6f 6c 2f 76 31 00`); and
2. the encoding of R in the profile of [CORE], Section 2.

Each signature covers the whole key, and the tool's `role`, `language`, `program` and
`built_from`. The prefix differs from a check receipt's, so a signature of one is never a signature
of the other.

### 11.2. Signing

A signer signs the signed bytes of the tool (Section 11.1) as it signs those of a check receipt
(Section 10.2).

### 11.3. Verification

The signatures of a tool **verify** if, and only if its `signed` conforms to this section and
every signature verifies under its public key, as Section 10.3 says for a check receipt, with the
signed bytes of Section 11.1. If they verify, a node may attribute the tool to the holder of the
private keys corresponding to `key`.

## 12. Security Considerations

**Authentication of keys, not of nodes.** Valid signatures show that the message was produced
by a holder of the private keys. They do not show who that holder is. Nodes establish which keys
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
data from `ext`, and its namespace from `required` if it is there, and obtain a valid unsigned
message.
A receiver that requires authentication therefore requires signatures (Section 7), rather than
verifying them only where they are present.

**Hybrid keys.** A key of both algorithms is forgeable only by a party that can forge both an
Ed25519 and an ML-DSA-65 signature of the same signed bytes (Sections 3 and 5). A quantum computer
that breaks Ed25519 [NIST-IR-8547] leaves it unforgeable, as does a flaw found in ML-DSA-65. Each
signature binds the other public key, because it covers the whole key, so neither can be removed
or replaced without detection ([RFC9955],
[Section 1.3.3](https://www.rfc-editor.org/rfc/rfc9955#section-1.3.3)).

**Private keys.** The security of this extension depends on the secrecy of private keys. A
private key that is compromised allows any party to sign messages that are attributed to the
corresponding key, unless the key also contains a public key of another algorithm whose private
key is not compromised.

**Key reuse.** A private key used for this extension SHOULD NOT be used for any other purpose,
nor in more than one key.
The domain-separation prefix (Section 3) prevents a signature from being valid in another
protocol only if that protocol does not sign messages beginning with the same bytes.

**Disclosure.** The key in a signed message identifies its signer to every party that
observes the message, and allows the messages of one signer to be linked.

**Check receipts.** The signatures of a check receipt show that a holder of the private keys
stated its result. They do not show that the checker returned that result. A check receipt
carries no time and cannot be withdrawn: a node stops trusting the check receipts of a key by no
longer choosing that key. Its prefix (Section 10.1) differs from that of an envelope (Section 3)
and from a check run's (Section 10.4), so that a signature of one is never valid for another.

## 13. References

### 13.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[FIPS204]
: National Institute of Standards and Technology, "Module-Lattice-Based Digital Signature
  Standard", FIPS PUB 204, August 2024, <https://doi.org/10.6028/NIST.FIPS.204>.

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

[RFC9864]
: Jones, M.B. and O. Steele, "Fully-Specified Algorithms for JSON Object Signing and Encryption
  (JOSE) and CBOR Object Signing and Encryption (COSE)", RFC 9864, October 2025,
  <https://www.rfc-editor.org/info/rfc9864>.

[RFC9964]
: Prorock, M. and O. Steele, "ML-DSA for JOSE and COSE", RFC 9964,
  May 2026, <https://www.rfc-editor.org/info/rfc9964>.

[RFC10073]
: Ounsworth, M., Gray, J., Pala, M., Klaußner, J., and S. Fluhrer, "Composite Module-Lattice-Based
  Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key Infrastructure", RFC 10073,
  November 2026, <https://www.rfc-editor.org/info/rfc10073>.

### 13.2. Informative References

[NIST-IR-8547]
: National Institute of Standards and Technology, "Transition to Post-Quantum Cryptography
  Standards", NIST IR 8547 (Initial Public Draft), November 2024,
  <https://doi.org/10.6028/NIST.IR.8547.ipd>.

[RFC9955]
: Bindel, N., Hale, B., Connolly, D., and F. Driscoll, "Hybrid Signature Spectrums", RFC 9955,
  July 2026, <https://www.rfc-editor.org/info/rfc9955>.
