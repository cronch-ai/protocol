// What cronch_protocol_test reads from files: the protocol's cbor.json vectors, this package's
// gleam.toml and the package's WebAssembly.

import fs from "node:fs";
import * as cronch from "cronch-protocol";
import { BitArray, toList } from "./gleam.mjs";

// This module runs from build/dev/javascript/cronch_protocol/, four levels under js/gleam/.
const gleam = new URL("../../../../", import.meta.url);
const read = (relative: string) => fs.readFileSync(new URL(relative, gleam), "utf8");

/// Whether `value` holds an integer past 2^53 - 1, which the bindings' `Uint(Int)` can't.
function big(value: unknown): boolean {
  if (typeof value === "bigint") return value > BigInt(Number.MAX_SAFE_INTEGER);
  if (value instanceof Uint8Array || typeof value !== "object" || value === null) return false;
  return Object.values(value).some(big);
}

/// Each vector as `#(name, bytes, valid, big)`.
export function cbor_vectors(): any {
  const { vectors } = JSON.parse(read("../../vectors/cbor.json"));
  return toList(
    vectors.map((v: { name: string; hex: string; valid: boolean }) => {
      const bytes = new Uint8Array(Buffer.from(v.hex, "hex"));
      return [v.name, new BitArray(bytes), v.valid, v.valid && big(cronch.decodeCbor(bytes))];
    }),
  );
}

/// The `version` in this package's gleam.toml.
export function gleam_toml_version(): string {
  return read("gleam.toml").match(/^version = "([^"]+)"/m)![1];
}

/// The package's WebAssembly, compiled, as a runtime that imports `.wasm` files gives it.
export function compiled_wasm(): WebAssembly.Module {
  return new WebAssembly.Module(fs.readFileSync(new URL("../pkg/cronch_protocol_bg.wasm", gleam)));
}
