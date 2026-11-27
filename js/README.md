# cronch-protocol for JavaScript

The Rust reference implementation compiled to WebAssembly for Node.js. The bindings are in
`rust/cronch-protocol-wasm`; the generated TypeScript declarations describe the API.

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --locked --version "$(node -p 'require("./wasm-bindgen-version")')"
npm run build
npm test
```
