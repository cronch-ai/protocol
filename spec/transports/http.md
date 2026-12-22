# Cronch Federation Protocol: HTTP Transport (`http`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies how nodes of the Cronch federation protocol exchange messages over HTTP
[RFC9110]. A sender sends each message in a `POST` request of its own, as CBOR [RFC8949], and the
receiver answers a call with its response in the same exchange. A node describes itself, with its
endpoint, the protocol versions, extensions and languages it implements, its keys, and the logs
it hosts, in a document at a well-known URI [RFC8615], with the size of the largest message it
processes.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

The core of the protocol defines messages and their processing, and no transport ([CORE],
Section 1.1). Its calls require no connection or session state, since responses are correlated by
request hash ([CORE], Section 6.3). This document maps that model onto HTTP: one message per
request, and one response, if any, per exchange. It also defines a **node descriptor**, from which
a node learns where to send messages to another node, and what that node implements.

The protocol's semantics are unchanged by this document. Messages are processed as [CORE] and the
extensions specify, and no HTTP status code is a protocol result.

The discovery of nodes, the authentication of a node's operator, and rate limiting are outside the
scope of this document.

`http.cddl`, which accompanies this document, defines the structure of the node descriptor in CDDL
[RFC8610]. It is normative, together with the requirements in this document that CDDL cannot
express. It refers to the rules `namespace`, `link` and `hash` of `core.cddl` and the rule `key`
of `signed-v1.cddl`.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, the terms of HTTP defined in
[RFC9110], and the following:

Endpoint
: The URI to which a node receives messages (Section 2).

Node descriptor
: The document in which a node states its endpoint and what it implements (Section 4).

## 2. Endpoints

A node that receives messages over HTTP has an **endpoint**: an absolute URI [RFC3986] whose
scheme is `https` ([RFC9110], Section 4.2.2), such as `https://node.example/`, or whose scheme is
`http` and whose authority is a **loopback authority**: `127.0.0.1`, `[::1]` or `localhost`,
optionally followed by `:` and a port of one or more digits, such as `http://127.0.0.1:8787/`. A
node states its endpoint in its node descriptor (Section 4).

A sender MUST use HTTP over TLS [RFC8446] for every request that this document defines, except to
an `http` endpoint, and MAY use any version of HTTP: HTTP/1.1 [RFC9112], HTTP/2 [RFC9113] or
HTTP/3 [RFC9114].

Note: A loopback authority names the sender's own machine, which no other machine can reach or
intercept, so TLS adds nothing there. Browsers make the same exception for secure contexts
[SECURE-CONTEXTS].

## 3. Messages

### 3.1. Requests

A sender sends a message to a node in a `POST` request ([RFC9110], Section 9.3.3) to the node's
endpoint, whose content is the encoding of exactly one envelope ([CORE], Section 5.1), and whose
`Content-Type` is `application/cbor` ([RFC8949], Section 9.5). A sender SHOULD include
`Accept: application/cbor`.

The receiver processes the envelope as [CORE], Section 8, specifies, and answers the request as
follows.

| Message | Status code | Content |
|---|---|---|
| A call that the receiver answers | `200 OK` | The response envelope |
| A response, or an unsolicited object | `202 Accepted` | None |
| A message that the receiver discards | `400 Bad Request` | None |

`200 OK`
: The receiver answers a call with its response ([CORE], Section 6), whatever its result, failures
  included. The content is the encoding of exactly one envelope, and its `Content-Type` is
  `application/cbor`.

`202 Accepted`
: The receiver does not respond to a response or an unsolicited object ([CORE], Section 5.1), and
  answers its request with no content.

`400 Bad Request`
: The receiver discards the message, as [CORE], Section 8, or an extension requires it to, and
  answers its request with no content.

A receiver MUST NOT answer a call with `202 Accepted`. A receiver that declines a call answers it
with a response whose result is a failure with the reason `refused` ([CORE], Section 5.3), with
`200 OK`, and not with an HTTP error, so that the requester can correlate it with its request.

The **size** of a message is the length of its envelope's encoding: the content of the `POST`
after any `Content-Encoding` is removed. Let `N` be the `max_message_bytes` of the receiver's
current descriptor (Section 4). A receiver MUST answer a message larger than `N` with
`413 Content Too Large` and no content, without processing it, and MUST NOT answer a message of at
most `N` with `413`. A sender that holds the receiver's descriptor SHOULD NOT send it a message
larger than `N`.

A receiver MAY also answer with any other status code that [RFC9110] defines, with its meaning
there, and with no envelope as content, for example:

- `415 Unsupported Media Type` for a request whose `Content-Type` is not `application/cbor`;
- `429 Too Many Requests` [RFC6585], or `503 Service Unavailable`, with a `Retry-After` field
  ([RFC9110], Section 10.2.3), when it is unwilling to process the message now.

Note: A message that the core discards gets no protocol response, and `400 Bad Request` carries
nothing on which a sender could rely. It tells an honest sender that its message went unheard,
which a dropped connection would not.

### 3.2. Responses

A requester that receives `200 OK` processes the content as a message ([CORE], Section 8), and
correlates it by its `request` ([CORE], Section 6.3), not by the exchange in which it arrived.
In particular, it MUST discard content that is not one envelope, or whose `request` is not the
request hash of a call it sent.

A requester MUST NOT treat any status code as a result of its call. A requester that receives no
response to a call, for whatever reason, has no result, as if it had ceased waiting ([CORE],
Section 6.4).

### 3.3. Retransmission

A requester MAY send a call again, as the same bytes, for example after a connection is lost. The
request hash is the same, so any response answers both ([CORE], Section 6.3). A responder MAY
answer a call it has already answered with its earlier response.

Note: `POST` is not idempotent in HTTP ([RFC9110], Section 9.2.2). A core call has no effect on
its responder, so sending it again is safe. An extension call may have effects, such as starting a
job (`jobs/v1`), and the extension states whether it may be sent again.

Note: A call whose answer takes longer than an HTTP exchange can wait suits `jobs/v1`, which
answers at once and lets the requester poll. `deadline/v1` tells a responder how long the
requester will wait.

A receiver MAY redirect a request with `307 Temporary Redirect` or `308 Permanent Redirect`
([RFC9110], Section 15.4), which preserve the method and content, and a sender MAY follow such a
redirect to another URI that is an endpoint (Section 2). A sender MUST NOT follow any other
redirect of a `POST`.

## 4. Node Descriptors

```cddl
descriptor = {
  "type": "node",
  "endpoint": tstr,
  "versions": [+ uint],
  "extensions": [* namespace],
  "languages": [* link],
  "keys": [* key],
  "max_message_bytes": uint,
  ? "logs": [+ hash],
}
```

A node's **descriptor** is a CBOR map, encoded in the profile of [CORE], Section 2, that matches
the rule `descriptor` of `http.cddl`. A node that has an endpoint SHOULD serve its descriptor in
answer to `GET` ([RFC9110], Section 9.3.1) at the well-known URI ([RFC8615]) `/.well-known/cronch`
of the origin [RFC6454] that it operates, an `https` origin or an `http` origin whose authority is
a loopback authority, for example `https://node.example/.well-known/cronch`, with `200 OK` and
the `Content-Type` `application/cbor`.

`endpoint`
: The node's endpoint (Section 2). It need not be at the descriptor's origin.

`versions`
: The protocol versions that the node implements, the `version`s of the envelopes it accepts
  ([CORE], Section 5.1), in strictly ascending order.

`extensions`
: The namespaces of the extensions that the node implements ([CORE], Section 5.2).

`languages`
: Links to the languages for which the node answers calls ([CORE], Section 4.1).

`keys`
: The keys with which the node signs messages under `signed/v1` [SIGNED], in the encoding of
  that extension. The list is empty if the node signs none.

`max_message_bytes`
: The size, in bytes, of the largest message that the node processes (Section 3.1).

`logs`
: Optional. The names of the logs that the node hosts ([EXCHANGE], Section 9), each a hash
  ([CORE], Section 3.2). It is present only if the node hosts a log, and then `extensions` MUST
  contain `exchange/v1`. A party reads each log by the call `exchange/v1:read` ([EXCHANGE],
  Section 9.4).

The elements of each of `extensions`, `languages`, `keys` and `logs` MUST appear in strictly ascending
order of their encodings, as map keys do, and therefore without repetition. The map is closed, as
are the maps of the core ([CORE], Section 2.3): it MUST NOT contain any key that this section does
not define.

A node that receives a descriptor MUST reject it if it violates the encoding profile, does not
match `http.cddl`, violates the order of its lists, has `logs` but no `exchange/v1` in `extensions`,
or has an `endpoint` that is neither an
absolute URI whose scheme is `https` and whose authority is not empty ([RFC9110], Section 4.2.2)
nor one whose scheme is `http` and whose authority is a loopback authority (Section 2).

A descriptor is advice. A node that relies on it may still find that a call is answered
`unsupported` ([CORE], Section 5.3), for example because the descriptor it holds is out of date.
A node MAY cache a descriptor as HTTP caching [RFC9111] permits.

Note: A later version of this document may add keys to the descriptor. A node that implements this
version rejects a descriptor with any other key, as it rejects any open map.

## 5. Security Considerations

**Correctness is unaffected.** Every result is checked by its receiver ([CORE], Section 1.4), and
no status code is a result, so a faulty or hostile transport, receiver or intermediary can lose
messages but cannot cause an invalid construction to be accepted.

**Authenticity.** TLS authenticates the receiver's origin, not the sender of a message, and an
intermediary that terminates TLS may alter messages. `signed/v1` authenticates a message end to
end.

**Keys in a descriptor.** A descriptor binds keys to an origin only as far as TLS authenticates
the origin that served it. A node that attributes a signed message to the operator of an origin on
the strength of its descriptor trusts that origin's certificate.

**Requests to other origins.** A node that sends requests to endpoints that other nodes name, for
example in a descriptor, can be made to send requests to hosts it did not choose, including hosts
on its own network. Such a node should restrict the hosts to which it sends requests. A loopback
endpoint (Section 2) that another machine names is the sending node's own machine, not that
other's.

**Resource exhaustion.** A receiver bounds the size of the messages it processes, and declares that
bound (Section 3.1). It also bounds the rate at which it processes them, and may refuse any call
([CORE], Section 8).

## 6. IANA Considerations

This document requests the registration of the following well-known URI in the "Well-Known URIs"
registry, according to [RFC8615], Section 3.1:

URI suffix
: `cronch`

Change controller
: The editors of this document.

Specification document(s)
: This document.

Status
: provisional

## 7. References

### 7.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[EXCHANGE]
: "Cronch Federation Protocol: Fair Exchange (`exchange/v1`)", version 1, `spec/exchange-v1.md`.

[SIGNED]
: "Cronch Federation Protocol: Signed Messages (`signed/v1`)", version 1, `spec/signed-v1.md`.

[SECURE-CONTEXTS]
: West, M., "Secure Contexts", W3C Candidate Recommendation,
  <https://www.w3.org/TR/secure-contexts/#is-origin-trustworthy>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3986]
: Berners-Lee, T., Fielding, R., and L. Masinter, "Uniform Resource Identifier (URI): Generic
  Syntax", STD 66, RFC 3986, January 2005, <https://www.rfc-editor.org/info/rfc3986>.

[RFC6454]
: Barth, A., "The Web Origin Concept", RFC 6454, December 2011,
  <https://www.rfc-editor.org/info/rfc6454>.

[RFC6585]
: Nottingham, M. and R. Fielding, "Additional HTTP Status Codes", RFC 6585, April 2012,
  <https://www.rfc-editor.org/info/rfc6585>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8446]
: Rescorla, E., "The Transport Layer Security (TLS) Protocol Version 1.3", RFC 8446, August 2018,
  <https://www.rfc-editor.org/info/rfc8446>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

[RFC8615]
: Nottingham, M., "Well-Known Uniform Resource Identifiers (URIs)", RFC 8615, May 2019,
  <https://www.rfc-editor.org/info/rfc8615>.

[RFC8949]
: Bormann, C. and P. Hoffman, "Concise Binary Object Representation (CBOR)", STD 94, RFC 8949,
  December 2020, <https://www.rfc-editor.org/info/rfc8949>.

[RFC9110]
: Fielding, R., Ed., Nottingham, M., Ed., and J. Reschke, Ed., "HTTP Semantics", STD 97, RFC 9110,
  June 2022, <https://www.rfc-editor.org/info/rfc9110>.

[RFC9111]
: Fielding, R., Ed., Nottingham, M., Ed., and J. Reschke, Ed., "HTTP Caching", STD 98, RFC 9111,
  June 2022, <https://www.rfc-editor.org/info/rfc9111>.

[RFC9112]
: Fielding, R., Ed., Nottingham, M., Ed., and J. Reschke, Ed., "HTTP/1.1", STD 99, RFC 9112, June
  2022, <https://www.rfc-editor.org/info/rfc9112>.

[RFC9113]
: Thomson, M., Ed. and C. Benfield, Ed., "HTTP/2", RFC 9113, June 2022,
  <https://www.rfc-editor.org/info/rfc9113>.

[RFC9114]
: Bishop, M., Ed., "HTTP/3", RFC 9114, June 2022, <https://www.rfc-editor.org/info/rfc9114>.
