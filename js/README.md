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
