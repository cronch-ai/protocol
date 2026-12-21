import assert from "node:assert/strict";
import { createPrivateKey, sign } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.ts";
import { hex, thrown, unchecked, unhex } from "./cronch.ts";
import type { CborValue } from "./cronch.ts";

const vectors: { hex: string; name: string; valid: boolean }[] = JSON.parse(
  fs.readFileSync(path.join(import.meta.dirname, "..", "..", "vectors", "cbor.json"), "utf8"),
).vectors;

test("every cbor.json vector: a valid one decodes and re-encodes to its bytes, an invalid one throws", () => {
  for (const v of vectors) {
    if (v.valid) {
      assert.equal(hex(cronch.encodeCbor(cronch.decodeCbor(unhex(v.hex)))), v.hex, v.name);
    } else {
      const e = thrown(() => cronch.decodeCbor(unhex(v.hex)));
      assert.equal(e.name, "CronchError", v.name);
      assert.equal(e.kind, "invalid", v.name);
    }
  }
});

test("values map to JavaScript as documented", () => {
  // {"a": 1, "b": [h'01', "x"]}
  assert.deepEqual(cronch.decodeCbor(unhex("a2616101616282410161" + "78")), {
    a: 1n,
    b: [Uint8Array.of(1), "x"],
  });
  // 2^64 - 1 is exact as a bigint.
  assert.equal(cronch.decodeCbor(unhex("1bffffffffffffffff")), 2n ** 64n - 1n);
});

test("encodeCbor sorts map keys by their encodings: shorter first, then bytewise", () => {
  // {"b": 1, "aa": 2, "a": 3} encodes as {"a": 3, "b": 1, "aa": 2}.
  assert.equal(hex(cronch.encodeCbor({ b: 1, aa: 2, a: 3 })), "a3616103616201626161" + "02");
});

test("a number and a bigint of the same integer encode the same", () => {
  assert.equal(hex(cronch.encodeCbor(1000)), "1903e8");
  assert.equal(hex(cronch.encodeCbor(1000n)), "1903e8");
});

test("a key named __proto__ is an ordinary map key both ways", () => {
  const bytes = unhex("a1695f5f70726f746f5f5f01"); // {"__proto__": 1}
  const value = cronch.decodeCbor(bytes);
  assert.equal(Object.getPrototypeOf(value), Object.prototype);
  assert.deepEqual(Object.keys(value), ["__proto__"]);
  assert.equal(hex(cronch.encodeCbor(value)), hex(bytes));
});

test("a link round-trips as a CborLink naming its hash", () => {
  const hash = cronch.hashOf(new TextEncoder().encode("abc"));
  const bytes = cronch.encodeCbor({ to: cronch.link(hash) });
  // {"to": 42(h'00' + CID)}
  assert.match(hex(bytes), /^a162746fd82a582500017112/);
  const value = cronch.decodeCbor(bytes);
  assert.equal(unchecked(value).to.hash, hash);
  assert.equal(hex(cronch.encodeCbor(value)), hex(bytes));
  // An object shaped like a link is a map, not a link.
  assert.equal(hex(cronch.encodeCbor({ hash })).slice(0, 10), "a164686173");
});

test("encodeCbor refuses what the profile has no encoding for", () => {
  for (const bad of [-1, 1.5, 2 ** 53, -1n, 2n ** 64n, null, undefined, true, "\ud800", [() => 0]]) {
    assert.throws(() => cronch.encodeCbor(unchecked(bad)), TypeError, String(bad));
  }
  let deep: CborValue = 0;
  for (let i = 0; i < 17; i++) deep = [deep];
  assert.throws(() => cronch.encodeCbor(deep), TypeError, "17 levels");
  const cyclic: CborValue[] = [];
  cyclic.push(cyclic);
  assert.throws(() => cronch.encodeCbor(cyclic), TypeError, "cyclic");
});

// RFC 8032, Section 7.1, test 1: the seed and its public key.
const seed = unhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60");
const pkcs8 = Buffer.concat([Buffer.from("302e020100300506032b657004220420", "hex"), seed]);
const ed25519 = (message: Uint8Array) =>
  new Uint8Array(sign(null, message, createPrivateKey({ key: pkcs8, format: "der", type: "pkcs8" })));

test("verifyBytes: an Ed25519 key, its signature of some bytes, and the same bytes changed", () => {
  const key = cronch.publicKey({ Ed25519: seed });
  // The key's text form is the hex of {"Ed25519": h'd75a98...'}.
  assert.equal(key, "a167456432353531395820d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
  const message = new TextEncoder().encode("signed bytes");
  const signature = ed25519(message);
  assert.equal(cronch.verifyBytes(key, message, { Ed25519: signature }), true);
  assert.equal(cronch.verifyBytes(key, new TextEncoder().encode("signed bytez"), { Ed25519: signature }), false);
  assert.equal(cronch.verifyBytes(key, message, {}), false, "no signature");
});

test("verifyBytes: a hybrid key needs both signatures, so Ed25519's alone fails", () => {
  const key = cronch.publicKey({ Ed25519: seed, "ML-DSA-65": seed });
  const message = Uint8Array.of(1, 2, 3);
  assert.equal(cronch.verifyBytes(key, message, { Ed25519: ed25519(message) }), false);
});

test("verifyBytes checks an effects/v1 outcome as spec/effects-v1.md, Section 5.2, defines its signed bytes", () => {
  // What platform's demo Node A did by hand with its own CBOR and node:crypto.
  const key = cronch.publicKey({ Ed25519: seed });
  const unsigned = { type: "effects/v1:outcome", runner: key, end: { result: "ok" } };
  const signedBytes = (outcome: CborValue) =>
    Buffer.concat([
      new TextEncoder().encode("cronch/effects/v1/outcome"),
      Uint8Array.of(0),
      cronch.encodeCbor(outcome),
    ]);
  const outcome = { ...unsigned, signature: { Ed25519: ed25519(signedBytes(unsigned)) } };
  const { signature, ...rest } = outcome;
  assert.equal(cronch.verifyBytes(outcome.runner, signedBytes(rest), signature), true);
  rest.end = { result: "changed" };
  assert.equal(cronch.verifyBytes(outcome.runner, signedBytes(rest), signature), false);
});

// RFC 8032, Section 7.1, TEST 1's public key.
const rfc8032Public = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a";
// "Ed25519" (67 45643235353139) then 32 bytes (5820), and "ML-DSA-65" (69 4d4c2d4453412d3635)
// then 1952 bytes (5907a0).
const ed25519Entry = "67456432353531395820" + rfc8032Public;
const mlDsa65Entry = "694d4c2d4453412d36355907a0" + "22".repeat(1952);

test("parseKey: a key's text form is the hex of its map; it gives back the public keys", () => {
  assert.deepEqual(cronch.parseKey("a1" + ed25519Entry), { Ed25519: unhex(rfc8032Public) });
  assert.deepEqual(cronch.parseKey("a1" + mlDsa65Entry), {
    "ML-DSA-65": new Uint8Array(1952).fill(0x22),
  });
  assert.deepEqual(cronch.parseKey("a2" + ed25519Entry + mlDsa65Entry), {
    Ed25519: unhex(rfc8032Public),
    "ML-DSA-65": new Uint8Array(1952).fill(0x22),
  });
  const key = cronch.publicKey({ Ed25519: seed });
  assert.equal(hex(cronch.encodeCbor(cronch.parseKey(key) as CborValue)), key);
});

test("parseKey throws a TypeError for what isn't a key's text form", () => {
  for (const [why, text] of [
    ["the text form before signed/v1 became hybrid (0.13.0)", "ed25519:" + rfc8032Public],
    ["uppercase hex", ("a1" + ed25519Entry).toUpperCase()],
    ["an Ed25519 key of 31 bytes", "a1674564323535313958" + "1f" + "11".repeat(31)],
    ["an empty map", "a0"],
    ["another algorithm, X25519", "a1665832353531395820" + rfc8032Public],
    ["entries out of canonical order", "a2" + mlDsa65Entry + ed25519Entry],
  ]) {
    assert.equal(thrown(() => cronch.parseKey(text)).name, "TypeError", why);
  }
});
