# cronch-protocol for JavaScript

The Rust reference implementation compiled to WebAssembly, as an ES module that runs wherever
WebAssembly does. The bindings are in `rust/cronch-protocol-wasm`; the generated TypeScript
declarations describe the API. Each release attaches the package as `cronch-protocol-<version>.tgz`.

The module does not load its WebAssembly itself, so each runtime passes it in once, before any
other call. In Node.js:

```js
import fs from "node:fs";
import { initSync } from "cronch-protocol";

initSync({ module: fs.readFileSync(new URL(import.meta.resolve("cronch-protocol/cronch_protocol.wasm"))) });
```

A runtime that imports `.wasm` files as modules, such as a bundler's, passes the import instead:

```js
import wasm from "cronch-protocol/cronch_protocol.wasm";
import { initSync } from "cronch-protocol";

initSync({ module: wasm });
```

To build and test it:

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --locked --version "$(node wasm-bindgen-version.ts)"
npm ci
npm run build
npm run typecheck
npm test
```

## Gleam

`gleam/` is the Gleam package `cronch_protocol`: bindings to this package, released inside its
tarball, so a Gleam node calls the reference implementation instead of keeping its own copy.
`cronch_protocol/hash` has content hashes, `cronch_protocol/cbor` values of the encoding
profile, and `cronch_protocol/signed` `signed/v1` verification. A project that installs the
tarball depends on the bindings by path, which keeps the two at one release:

```toml
[dependencies]
cronch_protocol = { path = "node_modules/cronch-protocol/gleam" }
```

```gleam
import cronch_protocol/cbor
import cronch_protocol/hash

let assert Ok(bytes) = cbor.encode(cbor.Map([]))
hash.to_string(hash.of(bytes))
// "bafyreigbtj4x7ip5legnfznufuopl4sg4knzc2cof6duas4b3q2fy6swua"
```

Under Node.js (22.18 or later, which runs the bindings' TypeScript) the WebAssembly loads on first
use. Anywhere else, pass the compiled module to `cronch_protocol.load` once, before any other
call. To test the bindings, after `npm run build`: `cd gleam && gleam test`.
