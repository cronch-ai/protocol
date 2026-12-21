//// Gleam bindings to `cronch-protocol`, the npm package beside this one, so that a Gleam node
//// calls the protocol's reference implementation instead of keeping its own copy. Each binding
//// is one call into the package: `cronch_protocol/hash` for content hashes,
//// `cronch_protocol/cbor` for values of the encoding profile and `cronch_protocol/signed` for
//// `signed/v1` verification.
////
//// The package runs as WebAssembly, which must be loaded before any other call. Under Node.js the
//// bindings load it themselves on first use. Anywhere else, such as a Cloudflare Worker, pass the
//// compiled module to `load` once first: a binding called before then panics.

/// A compiled `cronch_protocol.wasm`, as a runtime that imports `.wasm` files as modules gives it
/// (`import wasm from "cronch-protocol/cronch_protocol.wasm"`).
pub type Wasm

/// Loads the package's WebAssembly from `wasm`, and returns the package's version. Loading it
/// again does nothing.
@external(javascript, "./cronch_protocol_ffi.mts", "load")
pub fn load(wasm: Wasm) -> Result(String, String)

/// The release of the loaded package, such as `"0.16.2"`.
@external(javascript, "./cronch_protocol_ffi.mts", "version")
pub fn version() -> String
