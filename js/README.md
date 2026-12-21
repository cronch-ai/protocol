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

The package also ships the reference node (`../node`), compiled to JavaScript, as
`cronch-protocol/node`. It loads the WebAssembly itself, in Node.js:

```js
import { call, newKey, put, serve } from "cronch-protocol/node";
```

And the conformance suite (`../node/conformance.ts`), as `cronch-protocol/conformance` and as a
command that checks any node by its URL and key:

```sh
npx cronch-conformance http://127.0.0.1:8787/ --key <node key>
```

And the Lean releases whose built-ins it translates (`lean4.ts`), each with its commit, its
`lean4` language and the summary of its built-ins that `lean4Translate` takes, so a node needn't
translate the built-ins itself:

```js
import { lean4Releases } from "cronch-protocol/lean4";

const [{ release, language, summary }] = lean4Releases(); // "4.35.0", language A, ...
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
