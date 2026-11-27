# The Cronch federation protocol: core

Version 1. Draft.

The federation protocol lets any party ask any other to help reach a goal, and get back work it can
check for itself. A party in the protocol is a **node**: an LLM, a theorem prover, an SMT solver, a
person, or a whole platform. The protocol doesn't care which.

This document is the core: the objects, the messages and the two calls every node needs, and how
each is encoded and named. Everything that needs judgment, trust or business logic (routing,
reputation, pricing, execution) is left to nodes, or to extensions. The design and its rationale are
in the Linear document "Cronch federation protocol: from proofs to effectful programs".

The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY are to be read as in RFC 2119 and RFC 8174,
when, and only when, they appear in all capitals.

`core.cddl`, beside this file, gives the shape of every message in CDDL (RFC 8610). It is normative,
together with the rules here that CDDL can't state.

## 1. Principles

1. **Receivers verify; they never believe.** No message asserts that something is correct. A
   receiver decides that by checking it, with a checker of its choice for the goal's language.
2. **Data, never authority to act.** No core message can make a node perform an effect. A
   construction is always a proposal.
3. **Content-addressed identity.** An object is named by the hash of its one encoding. Objects
   never carry their own hashes; receivers compute them.
4. **Language-agnostic.** A goal's language is a parameter. Lean is the first, not the only one.
5. **Stateless calls.** Requests and responses are separate messages, matched by the request's
   hash, so no connection or session has to stay open.
6. **A small core.** A feature belongs in the core only if a node that ignored it couldn't
   interoperate correctly. Everything else is an extension.

## 2. Encoding

Every message is one CBOR data item (RFC 8949), in the profile this section defines. The profile is
a subset of CBOR's core deterministic encoding (RFC 8949, section 4.2.1), so a CBOR library that
encodes deterministically produces the same bytes for the same value. Every value has exactly one
encoding in the profile, and that is what makes a hash a name.

### 2.1 The data items

A message MUST use only these:

| Major type | Item                                                              |
| ---------- | ----------------------------------------------------------------- |
| 0          | An unsigned integer, 0 to 2^64 - 1.                               |
| 2          | A byte string.                                                    |
| 3          | A text string, which MUST be well-formed UTF-8 (RFC 3629).        |
| 4          | An array.                                                         |
| 5          | A map, whose keys MUST all be text strings.                       |

Negative integers (major type 1), tags (6), and floating-point numbers and simple values (7),
`false`, `true` and `null` among them, MUST NOT appear.

### 2.2 The rules

- **Shortest arguments.** An item's argument (its integer value, or its length) MUST be in the
  shortest form that holds it: in the initial byte if it's below 24, else in 1, 2, 4 or 8 bytes,
  the fewest that hold it.
- **Definite lengths.** Indefinite lengths (additional information 31) MUST NOT appear, nor the
  reserved additional information 28 to 30.
- **Ordered, unique keys.** A map's keys MUST be in strictly ascending order of their encodings,
  compared bytewise: a shorter key first, and keys of one length by their bytes. So no key
  repeats.
- **Bounded nesting.** Arrays and maps MUST NOT nest more than 16 deep. A scalar has depth 0, and
  an array or map has one more than its deepest item.
- **One item.** A message is exactly one item, with no bytes after it.

A receiver MUST reject a message that breaks any of these rules, rather than repair it. A receiver
that accepted a second encoding of a value would name one object by two hashes.

The reference implementation's decoder is proved, with Verus, to accept exactly these encodings:
everything it accepts is a well-formed value in its one encoding, and it accepts the encoding of
every well-formed value (`rust/cronch-protocol/src/cbor/theorems.rs`).

### 2.3 Objects as maps

Each object and message is a map with text keys, its field names as this document gives them. Every
map has a `"type"` key, whose value names its kind (`"goal"`, `"construction"`, and so on), so a
decoder can tell any two kinds apart, and no two kinds' encodings can be equal.

A map MUST have every required key, MAY have the optional keys its kind lists, and MUST NOT have any
other key. A receiver MUST reject a map with a key its kind doesn't list. An object can't carry data
that one node acts on and another ignores. What's extensible goes in an envelope's `ext` (section
5.2).

## 3. Hashes

### 3.1 Content hashes

An object's **content hash** is the SHA-256 digest (FIPS 180-4) of the encoding of its **header**.
The header is the object with each large part replaced by that part's hash:

- each byte-string field (a goal's `spec`, a construction's `term`, a definition's `body`) by
  the SHA-256 digest of its bytes;
- each of a construction's `holes` by that goal's content hash.

Every other field is in the header as it is in the object. `core.cddl` gives each header's shape.

So objects and their parts form a Merkle DAG. An object's hash commits to all of its fields and,
through `context`, `deps`, `goal` and `holes`, to every object it refers to. Anyone can show that a
part is in an object by giving the object's header and the part: whoever checks it hashes the
header, compares the result with the object's hash, and finds the part's hash in the header. That
costs the header's size, not the object's, however large its term. Through a chain of headers, the
same works for a part of an object it refers to, at any depth.

Any change to an object, even renaming a bound variable in a term, changes its content hash. It is
the one kind of hash in the core: references, integrity checks and `fetch` all use it. Finding goals
that are equivalent but not identical is the job of the `reuse/v1` extension.

A part's hash is the digest of its bytes alone. That's safe: two objects with the same header have
parts with the same digests, so, unless SHA-256 has a collision, the same parts.

### 3.2 Encoding a hash

A hash is a byte string holding a multihash: the algorithm's code, the digest's length, then the
digest. In this version, the only algorithm is SHA2-256, so a hash is 34 bytes: `0x12`, `0x20` and
32 bytes of digest. A receiver MUST reject a hash with any other code or length.

A hash's text form, for people, logs and URLs, is `sha256:` followed by the digest in 64 lowercase
hexadecimal digits.

### 3.3 Hashes are computed, never declared

No object carries its own hash. Hashes appear only as references: a construction's `goal`, the
`context` and `deps` lists, `fetch`'s argument and a response's `request`, and in headers. A
receiver computes the hash of anything it receives, and MUST reject an object whose hash doesn't
match the hash it asked for or expected.

### 3.4 The algorithm

Hash comparisons only work if every node uses the same function, so each protocol version mandates
one algorithm. Changing it is a new protocol version. The algorithm code in each hash lets old and
new references coexist through a migration.

## 4. Objects

Goals, constructions and definitions are **objects**. They are pure: an object's content hash
determines it completely, so any node MAY cache one, and serve it to `fetch`, whoever first sent it.

### 4.1 Goal

```cddl
goal = {
  "type": "goal",
  "spec_lang": spec-lang,
  "spec": bstr,
  "context": [* hash],
}
```

A goal states what must be constructed.

- `spec_lang` names the language and version the goal is written in, such as `"lean4@4.35.0"`.
  Its language definition (section 7) says what counts as a valid construction.
- `spec` is the specification, in the language's encoding.
- `context` holds the content hashes of the definitions and constructions the specification
  depends on. It is a set: it MUST be in strictly ascending bytewise order, so it has no
  repeats, and two goals with the same dependencies have the same hash.

Which checker a node uses to decide a goal is the node's own choice, and is not part of the goal, so
a problem has the same identity whichever checker checks it.

### 4.2 Construction

```cddl
construction = {
  "type": "construction",
  "goal": hash,
  "term": bstr,
  "holes": [* goal],
  "deps": [* hash],
}
```

A construction is a proposed solution to a goal, possibly partial.

- `goal` is the content hash of the goal it claims to satisfy.
- `term` is the proposed term, in the goal's language's encoding.
- `holes` are the obligations it leaves open, in the order its term refers to them. Empty means
  complete.
- `deps` holds the content hashes of the constructions it uses. Like `context`, it MUST be in
  strictly ascending bytewise order.

**Holes are goals.** That is the whole account of partial work, delegation and decomposition: a
construction with holes is a plan for further `solve` calls. When every hole is filled, the
language's composition (section 7) assembles the pieces into one term, which can be checked.

`holes` and `deps` are declared, not derived. A node with the language's toolchain could derive both
from the term, but generic nodes (routers, caches, relays) need them without one. A wrong
declaration is caught when the pieces are composed and checked, so it can waste work but never cause
a false acceptance.

A goal can have many valid constructions, each with its own content hash.

### 4.3 Definition

```cddl
definition = {
  "type": "definition",
  "spec_lang": spec-lang,
  "body": bstr,
  "context": [* hash],
}
```

A definition is anything a goal can refer to without asking for it to be constructed: a type, a
function, an effect signature. What kind of thing it is follows from its `spec_lang`. It is
immutable, so a new version is a new definition. `context` is as for a goal.

## 5. Messages

### 5.1 Envelope

```cddl
envelope = {
  "type": "envelope",
  "version": 1,
  "nonce": bstr .size (16..64),
  "payload": payload,
  "ext": extensions,
  "critical": [* namespace],
}

payload = goal / construction / definition / call / response
extensions = { * namespace => bstr }
```

Every message is one envelope.

- `version` is the protocol version, 1 for this document. A receiver MUST reject an envelope
  whose version it doesn't implement.
- `nonce` makes otherwise identical messages distinct, so that two identical requests have
  different hashes, and their responses can't be confused. It is 16 to 64 bytes. A sender SHOULD
  use 16 bytes from a cryptographically secure random source.
- `payload` is what the message carries: a call (section 6), a response, or an object sent
  unasked. A receiver MAY keep an object sent unasked, to serve to `fetch`, and MUST NOT respond
  to it.
- `ext` and `critical` carry extensions (section 5.2). Both are present in every envelope, empty
  when there are none.

Core messages are unsigned. Nothing in the core depends on who sent a message, because correctness
comes from local checking, and responses are matched by request hash. Authentication is the
`signed/v1` extension.

### 5.2 Extensions

`ext` maps each extension's **namespace** to its data, as bytes the extension defines. An extension
SHOULD encode its data in the profile of section 2. A namespace is the extension's name and major
version, such as `deadline/v1`, as `core.cddl` defines it.

A receiver ignores the extensions it doesn't implement, unless the sender lists them in `critical`.
`critical` holds namespaces, each of which MUST be a key of `ext`, in strictly ascending order of
their encodings, as map keys are. A receiver that doesn't implement every namespace in `critical`:

- MUST respond to a call with the failure `unsupported`, and MUST NOT act on it otherwise;
- MUST discard a response or an object sent unasked.

So anyone can add capabilities without changing the core, and a sender that needs a capability
honored can say so.

Extensions defined alongside this document, specified separately:

| Namespace      | What it adds                                                   |
| -------------- | -------------------------------------------------------------- |
| `signed/v1`    | Authentication: a sender's key and signature.                  |
| `reuse/v1`     | Finding constructions for equivalent goals, by identity hash.  |
| `deadline/v1`  | Relative, advisory deadlines.                                  |
| `budget/v1`    | Cost limits, in several units.                                 |
| `jobs/v1`      | Watching, collecting and cancelling work in progress.          |
| `execution/v1` | Performing effects, only at executors the principal chose.     |

### 5.3 Failure

```cddl
failure = {
  "type": "failure",
  "reason": reason,
  ? "detail": bstr .ne h'',
}
```

The core's reasons:

- `unsolved`: the node worked on the goal and has no construction to offer.
- `unsupported`: the node doesn't support the goal's `spec_lang`, or a namespace in the request's
  `critical`.
- `refused`: the node declines the request.

An extension's reasons are in its namespace, such as `deadline/v1:expired`. A receiver MUST treat a
reason it doesn't recognize as `unsolved`. `detail`, if present, is bytes the reason defines; it is
never empty.

## 6. Calls

```cddl
solve = { "type": "solve", "goal": goal }
fetch = { "type": "fetch", "hash": hash }

response = {
  "type": "response",
  "request": hash,
  "result": result,
}
```

A call is an envelope whose payload is `solve` or `fetch`. Its **request hash** is the SHA-256
digest of that envelope's encoding. An envelope isn't an object and has no header: its hash only
matches a response to its request. Its answer, if any, is an envelope whose payload is a `response`,
whose `request` is the request hash.

### 6.1 solve

`solve` asks a node to work on a goal. Its result is a construction for the goal, complete or
partial, or a failure.

### 6.2 fetch

`fetch` asks for the object with a content hash. Its result is that goal, construction or
definition, `not_found`, or a failure. A requester MUST compute the content hash of the object it
receives, and MUST reject it if it isn't the hash it asked for.

### 6.3 Matching responses

Calls are messages, not held-open connections. A responder MAY send its response whenever it is
ready, and a transport MAY retry or reconnect, without losing work or keeping state per call.

A requester MUST discard a response:

- whose `request` isn't the hash of a call it sent;
- whose result isn't one its call allows (a `solve` gets a construction or a failure; a `fetch`
  gets an object, `not_found` or a failure);
- whose result is a construction for a goal other than the one it asked to solve.

Whatever it keeps, it still checks before it relies on it.

### 6.4 Time

The core has no notion of time. No correctness property depends on it, and a requester can always
stop waiting on its own. Deadlines are the `deadline/v1` extension.

## 7. Language definitions

A goal's `spec_lang` names a language definition, which MUST define:

1. **Encoding:** how specifications, terms and definitions are written as bytes.
2. **Acceptance:** what it means for a complete term to satisfy a goal. Checkers implement it,
   and each node chooses which checker it trusts.
3. **Composition:** how the constructions for a construction's holes are substituted into its
   term, in the order of `holes`.

It MAY also define a normalization, for `reuse/v1`.

How a language is worked in (tactics, elaboration, search) is up to nodes. The core needs only
enough to assemble terms and check them.

A `spec_lang` is compared as exact bytes. Its language definition chooses it, and SHOULD write it as
`<language>@<version>`.

Results don't cross languages without a bridge. A translation between languages is itself a
construction: either certified, with its correctness a construction that can be checked, or a
trusted adapter, which each node decides whether to accept.

## 8. Receiving a message

A receiver MUST drop a message that isn't an envelope this document allows: one that breaks the
profile (section 2), doesn't match `core.cddl`, or breaks a rule here that `core.cddl` can't state
(an order, a hash's code and length, `critical` naming a namespace that `ext` lacks). It sends no
response, because it can't trust what it would answer.

Otherwise, a receiver applies section 5.2's rule for `critical`, then handles the payload: a call by
sections 6.1 and 6.2, a response by section 6.3, and an object sent unasked by section 5.1.

A receiver MAY drop any message larger than it is willing to read, and MAY refuse any call.

## 9. Versioning

The protocol version is in every envelope. Core changes are rare and breaking, and extensions carry
everything else. An extension that nearly every node implements can be folded into the core in a
later version (`signed/v1` and `deadline/v1` are the likely first).

A later version that changes what an object's fields mean gives that object a new `type`, so an
object's hash keeps one meaning across versions.

## 10. Conformance

An implementation conforms to this version if it follows every MUST here, and reads and writes every
message in `vectors/` as its file says. The vectors are language-neutral: hex, and what a conforming
implementation must do with it.

## 11. Security considerations

- **Unsigned messages.** Without `signed/v1`, anyone can send anything. That's safe for
  correctness, since everything is checked locally, but nodes that bill, rate-limit or keep
  reputation should require signatures.
- **Spam and exhaustion.** A node can always refuse, and drop large messages. `deadline/v1` and
  `budget/v1` bound the work a call asks for.
- **Goal privacy.** A goal can reveal what its requester is working on. Requesters choose which
  nodes see which goals.
- **Checker bugs.** A flawed checker accepts false constructions. Keep checkers small, prefer
  kernels implemented independently, and record which checker accepted each construction, so
  that its results can be found and checked again.
- **Parts in a header.** A header shows a part's hash, not the part. Giving someone a header to
  prove one part is in an object reveals the other parts' hashes, and with them which of a few
  guessable values a small part is. A part that must stay private should not be guessable.
- **Hash mismatches.** An object whose hash doesn't match its reference is rejected, and its
  sender can be treated as faulty.
- **Decoder bugs.** A decoder that accepted two encodings of a value would give one object two
  names. The profile is small for that reason, and the reference decoder is proved to accept
  exactly one encoding of each value.
