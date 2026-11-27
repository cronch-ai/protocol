# cronch-protocol for JavaScript

The reference implementation, `rust/cronch-protocol`, compiled to WebAssembly for Node.js, with
TypeScript declarations. The bindings are in `rust/cronch-protocol-wasm`.

## Building and Testing

Building requires Rust 1.88 or later, the `wasm32-unknown-unknown` target, and the
`wasm-bindgen` command at the version in `wasmBindgenVersion` in `package.json`.

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --version 0.2.130 --locked
npm run build
npm test
```

## API

| Function                   | Returns                                                     |
| -------------------------- | ----------------------------------------------------------- |
| `decodeObject(bytes)`      | The goal, construction or definition.                       |
| `encodeObject(object)`     | The object's encoding.                                      |
| `objectHeader(object)`     | The encoding of the object's header.                        |
| `contentHash(object)`      | The object's content hash.                                  |
| `decodeEnvelope(bytes)`    | The envelope.                                               |
| `encodeEnvelope(envelope)` | The envelope's encoding.                                    |
| `requestHash(envelope)`    | The hash a response to the envelope names in its `request`. |
| `decodeValue(bytes)`       | The value of the CBOR profile.                              |
| `encodeValue(value)`       | The value's encoding.                                       |
| `hashOf(bytes)`            | The SHA-256 digest of the bytes, in its text form.          |
| `parseHash(text)`          | The 32-byte digest of a hash in its text form.              |
| `formatHash(digest)`       | The text form of a 32-byte digest.                          |

The encoders return only bytes the decoders accept.

## Representation

Objects and messages are plain objects with the keys and `type` values of `spec/core.cddl`.

| Protocol                                    | JavaScript                                                    |
| ------------------------------------------- | ------------------------------------------------------------- |
| byte string                                 | `Uint8Array`                                                  |
| text string                                 | `string` without lone surrogates                              |
| hash                                        | `string`: `sha256:` and 64 lowercase hex digits               |
| `context`, `deps`, `holes`, `critical`      | array, sorted when decoded, sorted and deduplicated when encoded |
| `ext`                                       | object from namespace to `Uint8Array`                         |
| `version`                                   | `1`                                                           |
| absent `detail`                             | no `detail` key                                               |
| unsigned integer in a `CborValue`           | `bigint`; `encodeValue` also takes a non-negative safe integer `number` |
| map in a `CborValue`                        | `Map<string, CborValue>`                                      |

## Errors

Bytes or a structure the protocol does not allow throw an `Error` named `CronchError`. Its `kind`
is `unsupported_version` if the only defect is the protocol version, which is then in `version`
as a `bigint`, and `invalid` otherwise. A structure of the wrong shape throws a `TypeError`.
