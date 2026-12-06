# Cronch Federation Protocol: Common Effect Signatures

**Version:** 1\
**Status:** Draft

## Abstract

This document defines three effect signatures [EFFECTS] that most agents need: calling a language
model (`model`), making an HTTP request (`http`), and drawing random bytes (`random`). An effect
signature is identified by its content hash, so two nodes mean the same operation only if they use
the same signature. Publishing these three lets a program written against them run on any node,
with only its grant changed ([EFFECTS-V1], Section 4).

## Status of This Document

This document is a draft for discussion, and is subject to change. Implementations based on it
should expect incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

Each signature in this document is a definition whose `spec_lang` is `"effects@1"`, whose `body`
is the typed form `effects/signature` ([EFFECTS], Section 3) given in its section, and whose
`context` is empty. `vectors/signatures.json` gives the encoding of each, and its content hash,
which is its identity. Where this document and those bytes differ, the bytes hold.

This document states what each operation does, which an executor that implements the signature
performs ([EXECUTION], Section 2). As [EFFECTS], Section 3, notes, a proof about a program rests
only on the shapes of the operations, not on this prose.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

A signature's `cddl` is the text of the CDDL block in its section, with a line feed after each
line. Its `operations` are those of the table in its section, and declare no `units`.

## 2. model

```cddl
model-message = { "role": "system" / "user" / "assistant", "content": tstr }
model-complete-args = { "model": tstr, "messages": [+ model-message], "max_tokens": uint .ge 1 }
model-complete-response = { "content": tstr, "stop": "end" / "max_tokens" / "refused" }
```

| Operation  | `args`                | `response`                | `safety` |
| ---------- | --------------------- | ------------------------- | -------- |
| `complete` | `model-complete-args` | `model-complete-response` | `safe`   |

`complete` asks the language model named by `model` to continue the conversation `messages`, in
order, with one message of the role `assistant`, of at most `max_tokens` tokens of that model. The
response's `content` is the text of that message, and `stop` is why it ended: `end` if the model
finished, `max_tokens` if it reached the limit, and `refused` if the model or its provider declined
to answer. The names of models are the executor's.

Note: A model call does not change the state of the world, so it is `safe`, though it costs money,
which [EFFECTS-V1], Section 7, counts. Its response is data to the program, and a program that acts
on it can act only within its grant ([EFFECTS-V1], Section 12).

## 3. http

```cddl
http-field = [tstr, tstr]
http-get-args = { "uri": tstr, "fields": [* http-field] }
http-request-args = { "method": tstr, "uri": tstr, "fields": [* http-field], ? "content": bstr }
http-response = { "status": uint .ge 100 .le 599, "fields": [* http-field], "content": bstr }
```

| Operation | `args`              | `response`      | `safety` |
| --------- | ------------------- | --------------- | -------- |
| `get`     | `http-get-args`     | `http-response` | `safe`   |
| `request` | `http-request-args` | `http-response` | `unsafe` |

`request` sends one HTTP request ([RFC9110]) with the method `method`
([RFC9110], [Section 9](https://www.rfc-editor.org/rfc/rfc9110#section-9)), to the target `uri`,
with the header fields `fields`, in order, each a name and a value
([RFC9110], [Section 5](https://www.rfc-editor.org/rfc/rfc9110#section-5)), and with `content`
([RFC9110], [Section 6.4](https://www.rfc-editor.org/rfc/rfc9110#section-6.4)), if present. `get`
is `request` with the method `GET`
([RFC9110], [Section 9.3.1](https://www.rfc-editor.org/rfc/rfc9110#section-9.3.1)) and no content.
`uri` MUST be an absolute URI ([RFC3986],
[Section 4.3](https://www.rfc-editor.org/rfc/rfc3986#section-4.3)) whose scheme is `https`.

The response is the final response
([RFC9110], [Section 15](https://www.rfc-editor.org/rfc/rfc9110#section-15)): its status code, its
header fields in order, and its content. The executor follows no redirection: a `3xx` response is
the response. An executor that does not send the request, for example because its capability does
not permit the host, fails the `perform` ([EXECUTION], Section 6), and does not respond.

Note: `get` is `safe` because `GET` is a safe method
([RFC9110], [Section 9.2.1](https://www.rfc-editor.org/rfc/rfc9110#section-9.2.1)), so a grant can
permit reading without permitting writing.

## 4. random

```cddl
random-bytes-args = { "length": uint .ge 1 .le 1024 }
random-bytes-response = bstr
```

| Operation | `args`              | `response`              | `safety` |
| --------- | ------------------- | ----------------------- | -------- |
| `bytes`   | `random-bytes-args` | `random-bytes-response` | `safe`   |

`bytes` responds with `length` bytes, each drawn independently and uniformly at random. An executor
MUST draw them from a cryptographically secure source ([RFC4086]).

Note: The response is recorded in the transcript, so a replay of the run reads the same bytes
([EFFECTS-V1], Section 6.2).

## 5. Security Considerations

- **Disclosure.** Each operation sends its arguments to an executor, and through it, to a model's
  provider or to the host that `uri` names. A grant permits these signatures only through executors
  the principal trusts with what the program may send.
- **Reach.** `http` reaches any `https` host that the executor's capability permits. A principal
  limits it through the capability ([EFFECTS-V1], Section 4), not through the signature.
- **Randomness.** A program that needs randomness it can't predict uses `random`, not a seed from
  its input, which whoever chose the input knows.

## 6. References

### 6.1. Normative References

[EFFECTS]
: "Cronch Federation Protocol: Effects", version 1, `spec/languages/effects.md`.

[EXECUTION]
: "Cronch Federation Protocol: Execution of Effects", version 1, `spec/execution-v1.md`.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC3986]
: Berners-Lee, T., Fielding, R., and L. Masinter, "Uniform Resource Identifier (URI): Generic
  Syntax", STD 66, RFC 3986, January 2005, <https://www.rfc-editor.org/info/rfc3986>.

[RFC4086]
: Eastlake 3rd, D., Schiller, J., and S. Crocker, "Randomness Requirements for Security", BCP 106,
  RFC 4086, June 2005, <https://www.rfc-editor.org/info/rfc4086>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC9110]
: Fielding, R., Ed., Nottingham, M., Ed., and J. Reschke, Ed., "HTTP Semantics", STD 97, RFC 9110,
  June 2022, <https://www.rfc-editor.org/info/rfc9110>.

### 6.2. Informative References

[EFFECTS-V1]
: "Cronch Federation Protocol: Effectful Programs", version 1, `spec/effects-v1.md`.
