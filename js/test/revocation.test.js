import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import * as cronch from "./cronch.js";

const utf8 = (s) => new TextEncoder().encode(s);
const bytes = (n, from = 0) => new Uint8Array(n).map((_, i) => from + i);
const unhex = (s) => Uint8Array.from(s.match(/../g) ?? [], (b) => parseInt(b, 16));

const vectors = JSON.parse(
  readFileSync(new URL("../../vectors/revocation-v1.json", import.meta.url), "utf8"),
).vectors;

const goal = { type: "goal", spec_lang: "lean4@4.35.0", spec: utf8("1 = 1"), context: [] };
const envelope = (payload) => ({ type: "envelope", nonce: bytes(16), payload, ext: {}, required: [] });

function thrown(f) {
  try {
    f();
  } catch (e) {
    return e;
  }
  assert.fail("nothing thrown");
}

test("revocations are signed, and only valid ones are read", () => {
  const secret = bytes(32, 1);
  const revoked = cronch.contentHash(goal);
  const entry = cronch.revoke(secret, revoked, "a checker defect", undefined);
  assert.deepEqual(cronch.revocationOf(entry), {
    revoked,
    reason: "a checker defect",
    issuer: cronch.publicKey(secret),
  });
  const grounds = { name: "revocation/v1:rejected", evidence: [revoked] };
  assert.deepEqual(cronch.revocationOf(cronch.revoke(secret, revoked, "x", grounds)).grounds, grounds);
  const tampered = entry.slice();
  tampered[tampered.length - 1] ^= 1;
  assert.equal(cronch.revocationOf(tampered), undefined);
  for (const v of vectors.filter((v) => v.kind === "revocation")) {
    assert.equal(cronch.revocationOf(unhex(v.hex)) !== undefined, v.valid, v.name);
  }
});

test("the Merkle tree, proofs and checkpoints match the vectors", () => {
  const log = vectors.find((v) => v.kind === "log");
  const entries = log.entries.map(unhex);
  log.roots.forEach((root, k) => assert.deepEqual(cronch.merkleRoot(entries.slice(0, k)), unhex(root)));
  for (const p of log.inclusion) {
    const proof = cronch.inclusionProof(entries.slice(0, p.size), BigInt(p.index));
    assert.deepEqual(proof, p.proof.map(unhex));
    const root = unhex(log.roots[p.size]);
    assert.ok(cronch.verifyInclusion(entries[p.index], BigInt(p.index), BigInt(p.size), proof, root));
  }
  for (const p of log.consistency) {
    const proof = cronch.consistencyProof(entries.slice(0, p.second), BigInt(p.first));
    assert.deepEqual(proof, p.proof.map(unhex));
    const [first, second] = [unhex(log.roots[p.first]), unhex(log.roots[p.second])];
    assert.ok(cronch.verifyConsistency(BigInt(p.first), BigInt(p.second), proof, first, second));
  }
  for (const v of vectors.filter((v) => v.kind === "checkpoint")) {
    const key = `ed25519:${v.key}`;
    const got = cronch.verifyCheckpoint(v.note, v.origin, key);
    assert.equal(got !== undefined, v.valid, v.name);
    if (got) assert.deepEqual(got, { origin: v.origin, size: BigInt(v.size), root: unhex(v.root) });
  }
  const secret = bytes(32, 2);
  const root = cronch.merkleRoot(entries);
  const note = cronch.signCheckpoint("log.example.org/r", BigInt(entries.length), root, secret);
  const checkpoint = { origin: "log.example.org/r", size: BigInt(entries.length), root };
  assert.deepEqual(cronch.verifyCheckpoint(note, "log.example.org/r", cronch.publicKey(secret)), checkpoint);
  assert.deepEqual(cronch.checkpointOf(note), checkpoint);
  assert.equal(cronch.verifyCheckpoint(note, "log.example.org/r", cronch.publicKey(bytes(32, 3))), undefined);
});

test("log calls, results and data round-trip", () => {
  const log = "log.example.org/r";
  for (const call of [
    { kind: "latest", log },
    { kind: "entries", log, start: 0n, end: 10n },
    { kind: "inclusion", log, index: 2n, size: 3n },
    { kind: "consistency", log, first: 0n, second: 0n },
  ]) {
    assert.deepEqual(cronch.logCallOf(envelope(cronch.logCall(call))), call);
  }
  assert.equal(cronch.logCallOf(envelope({ type: "solve", goal })), undefined);
  assert.equal(thrown(() => cronch.logCall({ kind: "inclusion", log, index: 3n, size: 3n })).name, "CronchError");

  const secret = bytes(32, 2);
  const entries = [cronch.revoke(bytes(32, 1), cronch.contentHash(goal), "x", undefined), utf8("y")];
  const root = cronch.merkleRoot(entries);
  const note = cronch.signCheckpoint(log, 2n, root, secret);
  for (const result of [
    { kind: "checkpoint", checkpoint: note },
    { kind: "entries", entries },
    { kind: "inclusion", entry: entries[0], proof: cronch.inclusionProof(entries, 0n) },
    { kind: "consistency", proof: cronch.consistencyProof(entries, 1n) },
  ]) {
    assert.deepEqual(cronch.logResultOf(cronch.logResult(result)), result);
  }

  const data = {
    checkpoints: [note],
    evidence: [{ log, index: 0n, size: 2n, entry: entries[0], proof: cronch.inclusionProof(entries, 0n) }],
  };
  const fetched = cronch.withRevocationData(envelope({ type: "fetch", hash: cronch.contentHash(goal) }), data);
  assert.deepEqual(cronch.revocationDataOf(fetched), data);
  assert.equal(cronch.checkExtensions(fetched), undefined);
  const wrong = { ...data, evidence: [{ ...data.evidence[0], index: 1n, entry: entries[1] }] };
  assert.equal(thrown(() => cronch.withRevocationData(fetched, wrong)).name, "CronchError");
});
