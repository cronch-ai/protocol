// The bindings' one module that calls `cronch-protocol`. Each export converts Gleam values to the
// package's, calls it once, and converts back; the protocol's logic stays in the package.

import * as cronch from "cronch-protocol";
import { Some } from "../gleam_stdlib/gleam/option.mjs";
import { Array as CArray, Bytes, Link, Map as CMap, Text, Uint } from "./cronch_protocol/cbor.mjs";
import { to_string as hashText } from "./cronch_protocol/hash.mjs";
import { BitArray, Error as GError, Ok, toList } from "./gleam.mjs";

// Loading ---------------------------------------------------------------------------------------

let loaded = false;

function isLoaded(): boolean {
  if (loaded) return true;
  try {
    // A call before `initSync` throws: the module has no WebAssembly instance yet. Another
    // module of the same program may have loaded it already.
    cronch.version();
    loaded = true;
  } catch {}
  return loaded;
}

/// Under Node.js, reads and loads the package's WebAssembly on first use. `getBuiltinModule` is
/// synchronous and needs no import of `node:fs`, which a Worker's bundle couldn't resolve.
function ready(): void {
  if (isLoaded()) return;
  const fs = (globalThis as any).process?.getBuiltinModule?.("node:fs");
  const inWorker = (globalThis as any).navigator?.userAgent === "Cloudflare-Workers";
  if (fs && !inWorker) {
    const url = new URL(import.meta.resolve("cronch-protocol/cronch_protocol.wasm"));
    cronch.initSync({ module: fs.readFileSync(url) });
    loaded = true;
    return;
  }
  throw new Error("cronch-protocol's WebAssembly isn't loaded: call cronch_protocol.load first");
}

function attempt<T>(f: () => T): any {
  try {
    return new Ok(f());
  } catch (error: any) {
    return new GError(String(error?.message ?? error));
  }
}

export function load(wasm: WebAssembly.Module): any {
  return attempt(() => {
    if (!isLoaded()) cronch.initSync({ module: wasm });
    loaded = true;
    return cronch.version();
  });
}

export function version(): string {
  ready();
  return cronch.version();
}

// Bytes -----------------------------------------------------------------------------------------

function toBytes(bits: any): Uint8Array {
  if (bits.bitSize % 8 !== 0) throw new TypeError("a bit array that isn't whole bytes");
  // A byte-aligned bit array's bytes are its buffer, which is shared, not copied: a file of
  // megabytes crosses without a loop over its bytes.
  if (bits.bitOffset === 0) return bits.rawBuffer;
  return Uint8Array.from({ length: bits.byteSize }, (_, i) => bits.byteAt(i));
}

const fromBytes = (bytes: Uint8Array): any => new BitArray(bytes);

// Hashes ----------------------------------------------------------------------------------------

export function hash_of(bytes: any): string {
  ready();
  return cronch.hashOf(toBytes(bytes));
}

export function parse_hash(text: string): any {
  ready();
  try {
    return new Ok(fromBytes(cronch.parseHash(text)));
  } catch {
    return new GError(undefined);
  }
}

export function format_hash(digest: any): any {
  ready();
  try {
    return new Ok(cronch.formatHash(toBytes(digest)));
  } catch {
    return new GError(undefined);
  }
}

// CBOR ------------------------------------------------------------------------------------------

function toCbor(value: any): cronch.CborValue {
  if (value instanceof Uint) return value[0];
  if (value instanceof Bytes) return toBytes(value[0]);
  if (value instanceof Text) return value[0];
  if (value instanceof CArray) return value[0].toArray().map(toCbor);
  if (value instanceof Link) return cronch.link(hashText(value[0]));
  const entries: [string, any][] = (value as any)[0].toArray();
  const map = Object.fromEntries(entries.map(([k, v]) => [k, toCbor(v)]));
  if (Object.keys(map).length !== entries.length) throw new TypeError("a map with a key twice");
  return map;
}

/// `link` makes the `Link` of a hash's text: `Hash` is opaque, so only Gleam can make one.
function fromCbor(value: unknown, link: (text: string) => any): any {
  if (typeof value === "bigint") {
    if (value > BigInt(Number.MAX_SAFE_INTEGER))
      throw new RangeError("an integer past 2^53 - 1, which a JavaScript Int can't hold");
    return new Uint(Number(value));
  }
  if (typeof value === "string") return new Text(value);
  if (value instanceof Uint8Array) return new Bytes(fromBytes(value));
  if (Array.isArray(value)) return new CArray(toList(value.map((x) => fromCbor(x, link))));
  const object = value as Record<string, unknown>;
  // A link is the package's `CborLink`; a decoded map is a plain object.
  if (Object.getPrototypeOf(object) !== Object.prototype)
    return link((object as unknown as cronch.CborLink).hash);
  return new CMap(toList(Object.entries(object).map(([k, v]) => [k, fromCbor(v, link)])));
}

export function encode_cbor(value: any): any {
  ready();
  return attempt(() => fromBytes(cronch.encodeCbor(toCbor(value))));
}

export function decode_cbor(bytes: any, link: (text: string) => any): any {
  ready();
  try {
    return new Ok(fromCbor(cronch.decodeCbor(toBytes(bytes)), link));
  } catch {
    return new GError(undefined);
  }
}

// signed/v1 -------------------------------------------------------------------------------------

const option = (o: any): Uint8Array | undefined => (o instanceof Some ? toBytes(o[0]) : undefined);

export function verify_bytes(key: string, message: any, signatures: any): any {
  ready();
  const data: cronch.SignaturesData = {};
  const ed25519 = option(signatures.ed25519);
  const mlDsa65 = option(signatures.ml_dsa_65);
  if (ed25519) data.Ed25519 = ed25519;
  if (mlDsa65) data["ML-DSA-65"] = mlDsa65;
  return attempt(() => cronch.verifyBytes(key, toBytes(message), data));
}
