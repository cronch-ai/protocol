# Conformance vectors

Language-neutral tests for spec/core.md. An implementation conforms if it does what each vector
says. Each file is JSON: a `description` of what its vectors mean, and a list of `vectors`, each
with a `name`, its bytes as lowercase `hex`, and whether it's `valid`.

| File            | What it tests                                                                                         |
| --------------- | ----------------------------------------------------------------------------------------------------- |
| `cbor.json`     | The CBOR profile (section 2). Valid: decodes, and re-encodes to the same bytes. Invalid: rejected.    |
| `objects.json`  | Objects and their hashes (sections 3 and 4). Valid vectors give the `header`'s bytes and the `hash`. |
| `messages.json` | Envelopes and calls (sections 5 and 6). Valid vectors give the `request_hash`.                        |

An invalid object or message is well-formed CBOR in the profile that the spec still rejects. An
invalid message's `error` is `unsupported_version` when only its version is wrong, and `invalid`
otherwise.

The vectors are written by `rust/cronch-protocol/examples/gen_vectors.rs` and checked by
`rust/cronch-protocol/tests/vectors.rs`, which also validates every valid vector against
`spec/core.cddl`. Their bytes and hashes were also checked against an independent
implementation (Python's `cbor2`, with hashing written from the spec).
