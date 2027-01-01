# Cronch Federation Protocol: Core

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies the core of the Cronch federation protocol, by which a party may ask
another party to help satisfy a goal and receive results that it can verify independently. It
defines a canonical encoding based on CBOR, content-addressed identifiers that form a Merkle
directed acyclic graph, five object types (languages, goals, constructions, definitions and check
runs), a message envelope with an extension mechanism, and two calls (`solve` and `fetch`).
Extensions may add calls and results of their own.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 is finalized.

## 1. Introduction

### 1.1. Scope

The protocol allows any **node** (for example, a language model, a theorem prover, a constraint
solver, a person, or a platform that aggregates such parties) to request work toward a goal from
another node. Results are never accepted on the authority of their sender: each receiver checks
them with a checker of its own choosing, or trusts the check receipts of signers it has chosen
(Section 4.5).

This document specifies only the core: the objects, the messages and calls that all nodes are
required to support, and their encoding and identification. Routing, reputation, pricing,
settlement, and the execution of effects are outside its scope. They are left to implementations
or to extensions (Section 5.2). So is the transport by which nodes exchange messages.

Note: The transports published with this document are in `spec/transports/`, for example
`http.md`, which carries messages over HTTP.

`core.cddl`, which accompanies this document, defines the structure of every message in
CDDL [RFC8610]. It is normative, together with the requirements in this document that CDDL cannot
express.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

Node
: A party that sends or receives protocol messages.

Sender, Receiver
: The node that sends a given message, and the node that receives it.

Requester, Responder
: The node that sends a call, and the node that answers it.

Object
: A language family, a language, a goal, a construction, a definition, a check receipt or a tool
  (Section 4).

Language family
: An object naming a kind of language and the forms its goals, constructions and definitions
  take (Section 4.1).

Language
: An object fixing a language family and its prelude: what goals in it may name without a link
  (Section 4.1).

Goal
: An object stating what is to be constructed (Section 4.2).

Construction
: An object proposing a solution to a goal, possibly with holes (Section 4.3).

Hole
: An obligation left open by a construction: a goal that its term links to.

Definition
: An object that a goal may refer to without requesting its construction (Section 4.4).

Check receipt
: An object recording the result that one checker returned, run on one construction against one
  goal, signed by the node that ran the checker (Section 4.5).

Signer
: The node that signed a check receipt or a tool, identified by its key (Sections 4.5 and 4.6).

Trust
: A node trusts a check receipt when it relies on the check receipt's result in place of running
  the checker (Section 4.5).

Solves
: A construction solves a goal, for a node, when the node trusts a check receipt of that
  construction against that goal whose result is `passed` (Section 4.5). Whether a construction
  solves a goal depends on the node asking: each node chooses the check receipts it trusts.

Tool
: An object stating that a program has a role, such as checker, for a language,
  signed by the node that built it (Section 4.6).

Content hash
: The digest that identifies an object (Section 3.1).

Link
: A reference from one object to another, by content hash (Section 3.2).

Envelope
: The structure that carries every message (Section 5.1).

Call, Response
: A request for work or data, and the answer to it (Section 6).

Extension, Namespace
: An optional addition to the protocol, and the identifier under which it is carried
  (Section 5.2).

Requirement
: A namespace or extension name that a receiver must understand in order to act on a message
  (Section 5.2).

Checker
: A program that decides whether a construction satisfies a goal in a language (Section 7).

Form
: One of the encodings that a language family defines for its specifications, terms, definitions
  or preludes (Section 7.1).

Combinator
: A goal of the `combinators` language, stated in terms of other goals: their negation, their
  conjunction or their disjunction (Section 7.2).

### 1.4. Design Goals

Note: The following goals informed this design and are not themselves requirements.

1. **Verification by the receiver.** No message is correct on its sender's authority. A receiver
   establishes correctness by checking, or from the check receipts of signers it has chosen.
2. **No authority to act.** No core message causes a node to perform an effect. A construction
   is only a proposal.
3. **Content-addressed identity.** An object is identified by the hash of its unique encoding.
   Objects do not carry their own identifiers.
4. **Language independence.** The language in which goals are stated is a parameter of the
   protocol. Anyone can publish a language without changing the protocol.
5. **Stateless calls.** Requests and responses are independent messages, correlated by the hash
   of the request, so no connection or session state is required.
6. **A minimal core.** A feature belongs in the core only if a node that ignored it could not
   interoperate correctly. All other features are extensions.
7. **Everything that acts is a node.** A solver, a checker, a store, an executor, a runner and a
   hosted agent are all nodes, addressed by key and reached by the same calls. No message depends
   on where its peer runs, or on whether it runs inside another node. Being a node says how a
   party is reached, not whether it is trusted: a node that relies on another node's result,
   rather than checking for itself, trusts that node, as with a translation (Section 7).

## 2. Encoding

Every message is a single CBOR [RFC8949] data item, encoded in the profile defined in this
section. The profile is a subset of the core deterministic encoding of [RFC8949], Section 4.2.1.
A CBOR implementation that encodes deterministically therefore produces the same bytes for any
value in the profile. Each value has exactly one encoding in the profile.

### 2.1. Data Items

Only the following data items are permitted:

| Major type | Data item                                                         |
| ---------- | ----------------------------------------------------------------- |
| 0          | Unsigned integer, from 0 to 2^64 - 1.                             |
| 2          | Byte string.                                                      |
| 3          | Text string. It MUST be well-formed UTF-8 [RFC3629].              |
| 4          | Array.                                                            |
| 5          | Map. Every key MUST be a text string.                             |
| 6          | Tag 42, a link (Section 3.2), and no other tag.                   |

Negative integers (major type 1), tags other than 42, and floating-point numbers and simple
values (major type 7), including `false`, `true` and `null`, MUST NOT appear.

Note: The profile is therefore a subset of DAG-CBOR [DAG-CBOR], so every object is also a
DAG-CBOR block, and IPLD tools can follow its links.

### 2.2. Encoding Rules

1. The argument of each data item (its value or its length) MUST be encoded in the shortest form
   that can represent it: in the initial byte if it is less than 24, and otherwise in the
   smallest of 1, 2, 4 or 8 following bytes that can represent it.
2. Indefinite-length items (additional information 31) MUST NOT appear. The reserved values of
   additional information, 28 to 30, MUST NOT appear.
3. The keys of each map MUST appear in strictly ascending order of their encodings, compared
   bytewise. For text keys, this places a shorter key before a longer one, and orders keys of
   equal length by their bytes. It follows that no key appears more than once.
4. Arrays and maps MUST NOT be nested more than 16 levels deep. A data item that is neither an
   array nor a map, including a link, has depth 0. An array or map has a depth one greater than the greatest depth
   of the items it contains.
5. A message consists of exactly one data item. No bytes may follow it.

A receiver MUST reject any message that violates these rules. It MUST NOT attempt to repair the
message.

Note: Accepting a second encoding of a value would give one object two identifiers.

### 2.3. Representation of Objects and Messages

Every object and message is represented as a map with text keys, using the field names given in
this document. Every such map contains the key `"type"`, whose value identifies the kind of the
map (for example, `"goal"` or `"construction"`). The encodings of maps of different kinds are
therefore always distinct.

A map MUST contain every key that its kind requires. It MAY contain the optional keys that its
kind defines, and MUST NOT contain any other key. A receiver MUST reject a map that contains a key
its kind does not define.

Note: Core objects are closed so that no object can carry data that one node acts on and another
ignores. Extensibility is provided by an envelope's `ext` field (Section 5.2), and by the calls
and results that extensions define (Section 6.5).

## 3. Content Hashes

### 3.1. Definition

The **content hash** of an object is the SHA-256 digest [FIPS180-4] of the object's encoding.

An object refers to another object by a **link** to it (Section 3.2). The content hash of an
object therefore commits to every field of the object and, through its links, to every object it
refers to. Objects form a Merkle directed acyclic graph.

The content hash is the only kind of identifier in the core. It is used for links, for integrity
checks, and by `fetch`. Any change to an object, including a change that does not alter its
meaning, changes its content hash.

Note: Identifying goals that are equivalent but not identical is the function of the `reuse/v1`
extension.

### 3.2. Encoding

A **hash** is encoded as a byte string containing a multihash [MULTIHASH]: an algorithm code, the
length of the digest, and the digest. In this version of the protocol, the only permitted
algorithm is SHA2-256, so a hash is 34 bytes long: `0x12`, `0x20`, and a 32-byte digest. A
receiver MUST reject a hash with any other algorithm code or length.

A **link** is CBOR tag 42 wrapping a byte string of 37 bytes: `0x00` (the identity multibase
prefix that DAG-CBOR requires), `0x01` (CID version 1), `0x71` (the `dag-cbor` codec
[MULTICODEC]), and the content hash of the object linked to. A receiver MUST reject a tag 42
whose content is anything else.

```cddl
link = #6.42(bstr .size 37)
```

The **text representation** of a content hash, for use in logs, user interfaces and URLs, is the
CIDv1 [CID] of the `dag-cbor` codec: the character `b`, followed by the bytes `0x01`, `0x71` and
the hash, in lowercase base32 without padding ([RFC4648], Section 6). It is 59 characters long
and begins with `bafyrei`, and each content hash has exactly one.

| Bytes hashed | Hash (34 bytes)                    | Text representation                                           |
| ------------ | ---------------------------------- | ------------------------------------------------------------- |
| `abc`        | `1220ba7816bf...b410ff61f20015ad`  | `bafyreif2pall7dybz7vecqka3zo24irdwabwdi4wc55jznaq75q7eaavvu` |

Note: An object's encoding is a DAG-CBOR block (Section 2.1), and its text representation is the
CID that IPFS [IPFS] gives that block. Anyone can publish an object as a block, and anyone can
fetch it by that CID, check it by hashing it, and follow its links. The core neither requires
nor relies on this.

### 3.3. Computation by the Receiver

Objects do not contain their own content hashes. Hashes appear only in links, as the argument of
`fetch`, and in a response's `request`. A receiver computes the content hash of each object it
receives. It MUST reject an object whose content hash differs from the hash it requested or
expected.

### 3.4. Algorithm Agility

Each version of the protocol mandates a single hash algorithm, since hashes can be compared only
if every node computes them with the same function. A change of algorithm requires a new version
of the protocol. The algorithm code in each hash allows references under different algorithms to
coexist during a transition.

## 4. Objects

Language families, languages, goals, constructions, definitions, check receipts and tools are
**objects**. An object is fully
determined by its content hash. Any node MAY therefore store an object and supply it in response to
`fetch`, regardless of which node originally sent it.

The **links** of an object are the tag 42 items it contains, at any depth. A node reads them
without knowing the object's language, and finds what each link refers to by fetching it.

Note: For example, a construction C, whose term links to the goal H, which no construction fills
yet, and to the definition D, for a goal G whose spec links to D:

```mermaid
flowchart LR
  G["goal G"] -->|language| L["language L"]
  G -->|spec| D["definition D"]
  C["construction C"] -->|term| H["goal H: a hole"]
  C -->|term| D
  H -->|language| L
  L -->|family| F["language family F"]
```

C does not link to G. A construction may satisfy more than one goal, and a node that checks it
says against which (Section 6.3).

### 4.1. Language Family and Language

```cddl
language-family = {
  "type": "language_family",
  "name": tstr .ne "",
  "forms": tstr,
}

language = {
  "type": "language",
  "family": link,
  "prelude": form,
}
```

A **language family** is a kind of language: its name and its forms. It is published once, and
every language of the family links to it.

`name`
: A name for display, for example `"lean4"`. It carries no meaning: two families may share a
  name, and a node MUST NOT identify a family by its name.

`forms`
: The forms of the family's specifications, terms, definitions and preludes, as CDDL [RFC8610]
  (Section 7.1).

A **language** is a family and a prelude. Goals and definitions link to a language, never to a
family.

`family`
: A link to the language family.

`prelude`
: What goals and definitions in the language may name without a link, in one of the family's
  forms: for example, the definitions that a kernel knows by name, or the libraries that a
  verifier ships. A prelude may be empty.

Two families or two languages are the same only if their content hashes are: agreeing on a
language is linking the same hash.

A language names no checker and no version of any tool, and holds no text that says what it
accepts. A release of a tool that checks a language is a checker for that language (Section 7). A
change to what a language's goals may name without a link is a new prelude, and so a new
language, with its own content hash; goals stated in the old language keep their meaning.

Note: For example, the releases 4.35.0 and 4.37.0 of Lean are two languages of the family
`lean4`, whose preludes differ in the definitions of `Nat.gcd` and eight other built-ins; 4.35.0
and 4.36.0-rc2 make the same language.

### 4.2. Goal

```cddl
goal = {
  "type": "goal",
  "language": link,
  "spec": form,
}
```

A goal states what is to be constructed.

`language`
: A link to the language in which the goal is stated. It determines what constitutes a valid
  construction.

`spec`
: The specification, in one of the forms defined by the language (Section 7.1).

The checker with which a node evaluates constructions for a goal is chosen by that node and is not
part of the goal. A goal therefore has the same identity regardless of which checker is used.

### 4.3. Construction

```cddl
construction = {
  "type": "construction",
  "term": form,
}
```

A construction is a proposed solution to a goal, which may be partial.

`term`
: The proposed term, in one of the forms defined by a language (Section 7.1).

The goals that a construction's term links to are its **holes**: the obligations it leaves open.
A construction that links to no goal is **complete**.

Partial work, delegation and decomposition are all expressed through holes: each hole of a
partial construction may be the subject of further `solve` calls. A checker checks each
construction on its own, with each goal it cites taken as an assumption (Section 7): a partial
construction shows that its goal follows from the goals of its holes, and once every hole has a
construction that satisfies it, the goal is satisfied.

A hole is identified by its goal alone. Where a term requires the same goal at more than one
point, it has a single hole, and any construction for that goal fills every such point.

A language that makes a hole from a point of a term (a `sorry`, say) makes its goal the whole
context at that point: every enclosing variable and assumption is kept, whether or not the
point's own type uses it. A local step that proves a proposition becomes an assumption, since a
proof's value doesn't change what the goal means; a local definition of data keeps its value,
since it does. Dropping either can make a true goal false. Each language says how it tells
the two apart.

A goal may have any number of valid constructions, each with its own content hash.

### 4.4. Definition

```cddl
definition = {
  "type": "definition",
  "language": link,
  "body": form,
}
```

A definition is an object that a goal may refer to without requesting its construction, such as a
type, a function or an effect signature. Definitions are immutable; a revised definition is a new
definition. `language` is as defined for a goal, and `body` is the definition in one of the forms
defined by its language's family (Section 7.1).

A definition is well-formed only if its language's checker accepts it. A node SHOULD check a
definition before it stores it, or computes from it anything that a goal or a construction relies
on, such as an identity hash, and MUST NOT treat a goal or a construction that relies on a
definition its checker refuses as well-formed.

### 4.5. Check Receipt

```cddl
check-receipt = {
  "type": "check_receipt",
  "construction": link,
  "goal": link,
  "checker": link,
  "result": "passed" / "failed",
  "signed": bstr,
}
```

A check receipt is a signed statement that one checker, run on one construction against one goal,
returned `passed` or `failed`. It records what the run returned, not that it is true: whoever
reads it decides whether to trust it. The node that ran the checker signs it, and is its
**signer**.

`construction`
: A link to the construction that was checked.

`goal`
: A link to the goal that it was checked against.

`checker`
: A link to the object that is the program of the checker that ran. A checker is identified by
  this content hash alone: a changed program is another checker.

`result`
: `passed` if the checker accepted the construction against the goal, and `failed` if it rejected
  it. For a partial construction, the result is that of acceptance relative to its holes
  (Section 7).

`signed`
: The signer's key, and its signatures of the check receipt, as [SIGNED], Section 10, specifies.

A signer MUST NOT sign a check receipt whose `result` the checker did not return. A run of a
checker that ends without a result, for example because it was stopped, has no check receipt.

A node **trusts** a check receipt when it relies on the check receipt's result in place of running
the checker. A node MUST NOT trust a check receipt unless its signatures verify ([SIGNED],
Section 10.3). Each node chooses the signers whose check receipts it trusts, and for which
checkers.

Note: For example, the node with key N runs the checkers K and A on the construction C against
the goal G, and signs a check receipt for each run. A node that trusts N's check receipts for K
and for A relies on C without running either. A node that trusts no check receipts but its own
runs K and A itself, and signs a check receipt for each.

Note: Two check receipts with the same `construction`, `goal` and `checker` and different results
show that one of their signers is wrong. Any node finds out which by running the checker.

Note: A signer is a key. A node that knows a signer by a name for a set of keys, such as a DID,
trusts the check receipts of the keys the name stands for when it trusts them. How a name is
resolved to keys is outside the scope of this document.

Note: The content hash of a check receipt covers its signatures, so the same result signed by two
signers is two check receipts.

A node also reads the check receipts that earlier versions of the protocol wrote, as **check
runs**:

```cddl
check-run = {
  "type": "check_run",
  "construction": link,
  "goal": link,
  "checker": link,
  "verdict": "passed" / "failed",
  "signed": bstr,
}
```

A check run is the form a check receipt had before this version of the protocol, and a later
version removes it. A node MUST read a check run as the check receipt with the same
`construction`, `goal`, `checker` and `signed`, whose `result` is the check run's `verdict`,
except that it verifies the check run's signatures as [SIGNED], Section 10.4, specifies. A node
MUST NOT sign a check run.

A check run is an object of its own: its content hash is that of its own encoding, not that of the
check receipt it is read as.

Note: A node that holds check runs it signed signs each again as a check receipt, with the same
result, and does not run the checker again.

### 4.6. Tool

```cddl
tool = {
  "type": "tool",
  "role": tstr .ne "",
  "language": link,
  "program": link,
  "built_from": link,
  "signed": bstr,
}
```

A tool states that a program has a role for a language. The node that built the program signs it,
and is its signer.

`role`
: What the program does for the language. This document defines three roles, the steps from
  source text to a result:

  ```
  source --elaborator--> tool output --translator--> objects in the language --checker--> check receipt
  ```

  `checker` if the program decides whether a construction satisfies a goal in the language
  (Section 7); `translator` if it turns another tool's output into objects in the language; and
  `elaborator` if it turns source text into what a translator reads. A later document may define
  another role, such as a compiler's. A node MUST ignore a tool whose role it does not know, and
  MUST NOT take it for a tool of any role it knows.

`language`
: A link to the language.

`program`
: A link to the object that is the program. As for a check receipt, a changed program is another
  tool.

`built_from`
: A link to the sources the program was built from, so that any node can build it again and
  compare the content hashes.

`signed`
: The signer's key, and its signatures of the tool, as [SIGNED], Section 11, specifies.

Links run from a tool to its language, never back: a language is fixed when it is published, and
tools for it keep arriving. A program with a role for several languages has a tool for each.

A tool is not trust. A node chooses the checkers it trusts for each language (Section 7); a tool
lets it find them, and a false tool yields check receipts that fail or objects in another
language, which any node sees. A node MUST NOT take a tool as its signer's unless its signatures verify
([SIGNED], Section 11.3).

Note: For example, the node that builds Lean's kernel at 4.37.0 from its kept sources signs the
tool `{"role": "checker", "language": L, "program": P, "built_from": S}`, where L is the language
that 4.37.0's built-ins make.

## 5. Messages

### 5.1. Envelope

```cddl
envelope = {
  "type": "envelope",
  "version": 1,
  "nonce": bstr .size (16..64),
  "payload": payload,
  "ext": extensions,
  "required": [* requirement],
}

payload = object / call / response
object = language-family / language / goal / construction / definition / check-receipt / check-run /
  tool
extensions = { * namespace => bstr }
requirement = namespace / extension-name
```

Every message is an envelope.

`version`
: The protocol version: 1 for the version specified in this document. A receiver MUST reject an
  envelope whose version it does not implement.

`nonce`
: A value of 16 to 64 bytes that distinguishes otherwise identical messages, so that identical
  requests have distinct hashes and their responses cannot be confused. A sender SHOULD use 16
  bytes from a cryptographically secure random number generator.

`payload`
: The content of the message: a call (Section 6), a response, or an unsolicited object. A
  receiver MAY store an unsolicited object, for example to answer `fetch`, and MUST NOT respond
  to it.

`ext`
: The data of the extensions carried by the message (Section 5.2). It is always present, and is
  empty if the message carries no extension data.

`required`
: The message's requirements (Section 5.2): the namespaces and extension names that a receiver
  must understand in order to act on the message. It is always present, and is empty if the
  message has no requirements.

Core messages are not authenticated. No requirement of the core depends on the identity of a
sender, since correctness is established by local checking and responses are correlated by
request hash. Authentication is provided by the `signed/v1` extension.

### 5.2. Extensions

`ext` maps the **namespace** of each extension carried by the message to that extension's
**data**, as bytes whose format the extension defines. An extension SHOULD encode its data in the
profile of Section 2. A namespace consists of the extension's name and major version, for example
`deadline/v1`, with the syntax given in `core.cddl`. A message's **extensions** are the keys of
`ext`.

`required` lists the message's **requirements**, each a namespace or an extension name
(Section 6.5), in strictly ascending order of their encodings, as map keys are ordered
(Section 2.2), and therefore without repetition. A receiver **understands** a requirement if:

- it is a namespace, and the receiver implements that extension; or
- it is an extension name, and the receiver implements the extension whose namespace qualifies
  it, and acts on the message as that extension defines for the name.

Each extension defines which of its names may be requirements, and what acting on a message as it
defines for each one means. For example, `budget/v1` defines a unit's name as a requirement that
the receiver count that unit. A namespace that is a requirement MUST be a key of `ext`: requiring
an extension that carries no data has no meaning. An extension is **required** in a message if
its namespace is a requirement, and **advisory** if it is carried but not required.

A receiver ignores any advisory extension it does not implement. A receiver that does not
understand every requirement of a message:

- MUST respond to a call with the failure reason `unsupported`, whose `detail` lists the
  requirements it does not understand (Section 5.3), and MUST NOT otherwise act on the call; and
- MUST discard a response or an unsolicited object.

An extension may also define calls and results of its own.

Note: `required` serves the purpose of the `crit` header parameter of JOSE ([RFC7515],
Section 4.1.11) and COSE ([RFC9052], Section 3.1): it names what a receiver must understand,
without changing where the data of what it names is carried. Since it may name a part of an
extension, an extension that makes only some of its features mandatory needs no list of its own.

### 5.3. Failure

```cddl
failure = {
  "type": "failure",
  "reason": reason,
  ? "detail": bstr .ne h'',
}
```

The core defines the following reasons:

`unsolved`
: The responder attempted the goal and has no construction to offer.

`unsupported`
: The responder does not support the goal's language, or does not understand one or more of
  the call's requirements (Section 5.2) or the namespace of an extension call's `type`
  (Section 6.5).

`refused`
: The responder declines the request.

`missing`
: The responder lacks objects that a `solve`'s goal links, and could not get them (Section 6.1).

An extension's reasons are qualified by its namespace, for example `deadline/v1:expired`. A
receiver MUST treat a reason it does not recognize as `unsolved`. If present, `detail` contains
data whose format the reason defines, and MUST NOT be empty.

```cddl
unsupported-detail = [+ requirement]
```

A failure with the reason `unsupported` carries a `detail` if, and only if, the responder does
not understand one or more of the call's requirements, or the namespace of the call's `type`. The
detail is then a single data item encoded in the profile of Section 2 that matches the rule
`unsupported-detail`. It lists each such requirement, and each such namespace, once, in strictly
ascending order of their encodings.

```cddl
missing-detail = [+ hash]
```

A failure with the reason `missing` MUST carry a `detail`: a single data item encoded in the
profile of Section 2 that matches the rule `missing-detail`. It lists content hashes in strictly
ascending bytewise order, so each appears once.

## 6. Calls

```cddl
call = solve / fetch / extension-call

solve = { "type": "solve", "goal": goal, ? "objects": [+ object] }
fetch = { "type": "fetch", "hash": hash }

response = {
  "type": "response",
  "request": hash,
  "result": result,
  ? "objects": [+ object],
}
```

A call is an envelope whose payload is `solve`, `fetch`, or a call defined by an extension
(Section 6.5). The **request hash** of a call is the
SHA-256 digest of the envelope's encoding. An envelope is not an object; its
hash serves only to correlate a response with its request. A response is an envelope whose payload
is a `response` whose `request` is the request hash of the call it answers.

A response's `objects` carries objects that its result links to, at any depth, so that the
requester need not fetch each one. An object is **reachable** from the result if it is a link of
the result, when the result is an object, or a link of a reachable object in `objects`. Every
object in `objects` MUST be reachable, and `objects` MUST be in strictly ascending bytewise order
of the objects' content hashes. A responder MAY leave out any object, and SHOULD leave out one it
knows the requester has, such as one reachable from the goal of the `solve` it answers, or from
that goal's language. A requester computes each object's content hash itself, and fetches what it
still lacks (Section 6.2).

### 6.1. solve

`solve` requests work on a goal. Its result is a construction for that goal, complete or partial,
or a failure.

`objects` carries objects that the goal links to, at any depth, for a responder that could not
otherwise fetch them, for example because the requester has no endpoint. An object is
**reachable** if it is a link of the goal, or a link of a reachable object in `objects`. Every
object in `objects` MUST be reachable, and `objects` MUST be in strictly ascending bytewise order
of the objects' content hashes, so that none appears twice and the goal itself cannot appear.

The goal is the same goal, with the same content hash, whether or not objects come with it. A
responder computes each object's content hash itself, as for `fetch` (Section 6.2). It MAY store
the goal and the objects, as any object (Section 4), and then answer `fetch` for them. A requester
SHOULD leave out an object it knows the responder has, such as one reachable from a language the
responder declares.

A responder that lacks objects the goal links MAY answer with the failure `missing` (Section 5.3).
Its `detail` lists every content hash the responder lacks that is a link of the goal, or a link of
an object it has that is reachable from the goal. A responder MAY fetch such an object elsewhere
first. A responder that has a construction for the goal MUST return it instead.

A requester that receives `missing` SHOULD send the `solve` again, with each listed object in
`objects`, and every object reachable from it that the responder is not known to have. A requester
that has no listed object, or that already sent it, SHOULD treat the failure as `unsolved`.

Note: A responder can't name a link of an object it hasn't seen. If the goal `G` links `quad`,
which links `double`, a responder that has only `G` lists `quad`, and the requester sends `quad`
and `double`.

### 6.2. fetch

`fetch` requests the object with a given content hash. Its result is that object; `not_found`; or a failure. A requester MUST compute the content hash of any object it
receives in response, and MUST reject the object if that hash differs from the one requested.

### 6.3. Correlation of Responses

Calls do not require a persistent connection. A responder MAY send its response at any time, and a
transport MAY retransmit messages or reconnect, without loss of work and without per-call state.

A requester MUST discard a response if:

- its `request` is not the request hash of a call the requester sent;
- its result is not permitted for that call (a `solve` permits a construction or a failure; a
  `fetch` permits an object, `not_found` or a failure; and any call permits the extension results
  of Section 6.5); or
- its result is a failure with the reason `unsupported` or `missing` whose `detail` does not
  conform to Section 5.3.

Before relying on a construction it accepts, a requester MUST check it against the goal of its
`solve`, or trust a check receipt of it against that goal (Section 4.5).

### 6.4. Time

The core has no notion of time. No requirement of the core depends on it, and a requester may
cease waiting for a response at any time. Deadlines are provided by the `deadline/v1` extension.

### 6.5. Extension Calls and Results

```cddl
extension-call = { "type": extension-name, * tstr => any }
extension-result = { "type": extension-name, * tstr => any }
```

An extension MAY define calls, and results, of its own. The `type` of each is an **extension
name**: the namespace of the extension that defines it, a colon, and a name, with the syntax given
in `core.cddl` (for example, `reuse/v1:lookup`). The extension defines the other keys of each such
map. These maps are closed, as are the maps of the core (Section 2.3).

A receiver that does not implement an extension checks only that each of its calls and results is
a map in the profile of Section 2 whose `type` is an extension name. A receiver that implements
the extension MUST discard, without responding, a message whose call or result of that extension
does not match the extension's definition of it.

A receiver that does not implement the extension whose namespace qualifies the `type` of a call
MUST respond to the call with the failure reason `unsupported`, and MUST NOT otherwise act on it,
as if that namespace were one of the call's requirements (Section 5.2). An extension call is not
required to carry data under its namespace in `ext`, nor to list its namespace in `required`.

A call permits, in addition to the results of Section 6.3, an extension result whose namespace
either qualifies the call's `type` or is one of the call's extensions, if that extension defines the
result as one of that call. An extension call permits a failure, and no other core result.

Note: An extension call is a call in every other respect. It has a request hash, it is answered by
a `response`, and it may carry extensions.

## 7. Language Definitions

A language family is defined by its forms (Section 7.1) and by the documentation that comes with
them, such as the documents in `spec/languages/`. That documentation is not part of any object.
A language adds its prelude (Section 4.1).

Whether a construction satisfies a goal is what a **checker** decides: a program that, given a
construction and a goal in a language, and the objects they link to, returns the result `passed` or
`failed`. A checker checks a construction on its own: each goal its term links to, other than the
goal it is checked against, is taken as an assumption. A construction that satisfies its goal so
satisfies it **relative to its holes**, and does not satisfy it until every hole has a
construction that satisfies it; a node MUST NOT treat it as if it did. How a checker combines a
construction with the objects it links to, for example into the input of a kernel, is part of
the checker.

Each node chooses the checkers it trusts for each language, by their content hashes (Section 4.5).
No checker is part of a language: two checkers of one language that disagree are two checkers,
and a node's trust decides between them.

A family's documentation MAY also specify a normalization procedure or an identity function, by
which equivalent goals share an identity hash, for use by `reuse/v1`.

The means by which nodes produce terms in a language, such as tactics, elaboration or search, are
outside the scope of this document.

Note: The families published with this document are defined in `spec/languages/`, for example
`lean4.md`, and the vectors give the content hash of each family and of each language.

A construction in one language does not satisfy a goal in another. A translation between
languages may itself be expressed as a construction, which is either certified (its correctness is
itself a checkable construction) or a trusted adapter, which each node may accept or reject. The
same holds for a translation from a language's source text into one of its forms: a node that
relies on another node's translation trusts that node.

### 7.1. Forms

```cddl
form = { "type": tstr .ne "", * tstr => any }
```

A language family defines one or more **forms** for its specifications, terms, definitions and
preludes, as the CDDL in its `forms`. A `spec`, `term`, `body` or `prelude` is in exactly one form:
a map in the profile of Section 2 containing the key `"type"`, whose value names the form. A node
can therefore read the name of a form, and every link in it, without knowing the language.

The name of a form SHOULD have the form `<family>/<name>`, where `<family>` is the name of the
family that defines it. Forms of one family share it: a construction in one form may satisfy a
goal stated in another, as the family's checkers decide.

A form refers to another object only by a link, or by a name that the language's prelude gives.
Text that names an object, such as the name of a lemma in source text, is resolved by a table of
links within the form, which the family defines.

Note: A new form, or a new version of one, is a new value of `"type"`, and so a new family.

### 7.2. Combinators

The family `combinators` states goals in terms of other goals. Its forms are in
`spec/languages/combinators.cddl`, its one language has the empty prelude
`{"type": "combinators/prelude"}`, and the vectors give the content hash of each.

```cddl
combinators-not = {
  "type": "combinators/not",
  "goal": link,
}

combinators-all-of = {
  "type": "combinators/all_of",
  "goals": [2* link],
}

combinators-any-of = {
  "type": "combinators/any_of",
  "goals": [2* link],
}
```

`combinators/not`
: The goal that `goal` does not hold. A construction that satisfies it **refutes** `goal`.

`combinators/all_of`
: The goal that one construction satisfies every goal of `goals`.

`combinators/any_of`
: The goal that a construction satisfies one of `goals`.

The links of `goals` MUST be in ascending order of their encodings, and distinct, so that the
same goals make one combinator. A node MUST treat a combinator that breaks this rule as
ill-formed.

A construction for a combinator is checked by the checkers that a node trusts for the language of
the goals it combines: for `not`, a checker of the goal's language decides a term that refutes it,
in that language's own terms. A language whose checkers check no refutation has no refutations.

Note: For example, with G "every odd number is prime" in a language L, a construction for
`not(G)` is a term of L showing `9 = 3 * 3` and that 9 is odd and not prime, checked by L's
checkers.

Note: "A implies B" needs no combinator: a construction for B whose term links to the goal A is
a construction for B relative to its hole A (Section 7).

## 8. Message Processing

A receiver MUST discard, without responding, any message that does not conform to this document:
a message that violates the encoding profile (Section 2), that does not match `core.cddl`, or that
violates a requirement `core.cddl` does not express, such as an ordering, the algorithm code or
length of a hash, the order of `required`, a namespace in `required` that is not a key of `ext`,
or an object in the `objects` of a `solve` (Section 6.1) or a response (Section 6) that is out of
order or not reachable.

A receiver then applies the rules for requirements (Section 5.2) and for extension calls
(Section 6.5), and processes the payload: a call according to Sections 6.1, 6.2 and 6.5, a
response according to Section 6.3, and an unsolicited object according to Section 5.1.

A receiver MAY discard any message that exceeds a size it is willing to process, and MAY refuse
any call.

Note: In order:

```mermaid
flowchart TD
  msg[an envelope arrives] --> conforms{"conforms to this document?"}
  conforms -->|no| discard1[discard it]
  conforms -->|yes| understood{"understands every requirement? (Section 5.2)"}
  understood -->|"no, and it is a call"| unsupported["respond with the failure unsupported"]
  understood -->|"no, otherwise"| discard2[discard it]
  understood -->|yes| kind{payload}
  kind -->|call| call["answer it (Sections 6.1, 6.2 and 6.5)"]
  kind -->|response| response["correlate it with its call (Section 6.3)"]
  kind -->|object| object["store it or not, and never respond (Section 5.1)"]
```

## 9. Versioning

The protocol version is carried in every envelope. Changes to the core are expected to be
infrequent and incompatible; other additions are made through extensions. An extension that is
implemented by nearly all nodes may be incorporated into the core in a later version.

A later version that changes the meaning of an object's fields MUST assign that object a new
`type`, so that each content hash retains a single meaning across versions.

## 10. Conformance

An implementation conforms to this version of the protocol if it satisfies every requirement of
this document, and processes every test vector in the accompanying `vectors/` directory as that
vector's file specifies. The test vectors are independent of any programming language.

## 11. Security Considerations

**Unauthenticated messages.** Without `signed/v1`, any party can send any message. This does not
affect correctness, since every result is checked locally or trusted from a signed check receipt,
but nodes that bill, rate-limit or track reputation should require authentication.

**Check receipts.** A check receipt shows that the holder of a key stated a result, and not that
the result is true. A node that trusts a signer's check receipts for a checker trusts that signer
to have run that checker and reported what it returned. A false `passed` is exposed by any node that
runs the checker and signs `failed`.

**Resource exhaustion.** A node may refuse any call and discard any large message. `deadline/v1`
and `budget/v1` bound the work that a call may request.

**Confidentiality of goals.** A goal may reveal what its requester is working on. Requesters
determine which nodes receive which goals.

**Checker defects.** A defective checker may accept invalid constructions. Checkers should be kept
small, and independently implemented checkers are preferable. A check receipt names the checker
that returned its result, so that the results of a defective checker can be identified and checked again.

**Hash mismatches.** An object whose content hash does not match its reference is rejected, and
its sender may be treated as faulty.

**Decoder defects.** A decoder that accepts more than one encoding of a value would assign one
object more than one identifier. The encoding profile is deliberately small to reduce this risk,
and the invalid test vectors exercise each of its rules.

## 12. References

### 12.1. Normative References

[CID]
: Multiformats, "CID (Content IDentifier) Specification", <https://github.com/multiformats/cid>.

[DAG-CBOR]
: IPLD, "Specification: DAG-CBOR", <https://ipld.io/specs/codecs/dag-cbor/spec/>.

[FIPS180-4]
: National Institute of Standards and Technology, "Secure Hash Standard (SHS)", FIPS PUB 180-4,
  August 2015, <https://doi.org/10.6028/NIST.FIPS.180-4>.

[MULTICODEC]
: Multiformats, "Multicodec table", <https://github.com/multiformats/multicodec/blob/master/table.csv>.

[MULTIHASH]
: Multiformats, "Multihash", <https://github.com/multiformats/multihash>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3629]
: Yergeau, F., "UTF-8, a transformation format of ISO 10646", STD 63, RFC 3629, November 2003,
  <https://www.rfc-editor.org/info/rfc3629>.

[RFC4648]
: Josefsson, S., "The Base16, Base32, and Base64 Data Encodings", RFC 4648, October 2006,
  <https://www.rfc-editor.org/rfc/rfc4648#section-6>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

[RFC8949]
: Bormann, C. and P. Hoffman, "Concise Binary Object Representation (CBOR)", STD 94, RFC 8949,
  December 2020, <https://www.rfc-editor.org/info/rfc8949>.

[SIGNED]
: "Cronch Federation Protocol: Signed Messages (`signed/v1`)", version 1, `spec/signed-v1.md`.

### 12.2. Informative References

[IPFS]
: IPFS, "Content Identifiers (CIDs)", <https://docs.ipfs.tech/concepts/content-addressing/>. The
  `raw` and `dag-cbor` codecs are specified at <https://ipld.io/specs/codecs/>.

[RFC7515]
: Jones, M., Bradley, J., and N. Sakimura, "JSON Web Signature (JWS)", RFC 7515, May 2015,
  <https://www.rfc-editor.org/info/rfc7515>.

[RFC9052]
: Schaad, J., "CBOR Object Signing and Encryption (COSE): Structures and Process", STD 96,
  RFC 9052, August 2022, <https://www.rfc-editor.org/info/rfc9052>.
