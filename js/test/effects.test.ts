import assert from "node:assert/strict";
import { test } from "node:test";
import * as cronch from "./cronch.ts";
import { hex, unchecked, unhex } from "./cronch.ts";
import type { EffectsEntryData, Envelope } from "./cronch.ts";

const vectors = cronch.vectors("effects-v1.json");
const bytes = (n: number, from = 0) => new Uint8Array(n).map((_, i) => from + i);
const utf8 = (s: string) => new TextEncoder().encode(s);

function rejected(f: () => unknown) {
  assert.throws(f, (error) => error instanceof Error && error.name === "CronchError");
}

test("effects/v1 message vectors decode and validate", () => {
  for (const vector of vectors.filter((v) => v.kind === "message")) {
    const envelope = cronch.decodeEnvelope(unhex(vector.hex));
    if (!vector.valid) {
      rejected(() => cronch.checkExtensions(envelope));
      rejected(() => cronch.effectsCheck(envelope));
      continue;
    }
    cronch.checkExtensions(envelope);
    cronch.effectsCheck(envelope);
    assert.equal(cronch.requestHash(envelope), vector.request_hash, vector.name);
    if (vector.receiver !== undefined) {
      assert.ok(cronch.verifyEnvelope(envelope, [vector.receiver]), vector.name);
      assert.equal(cronch.effectsRunOf(envelope)?.input, "https://example.com/", vector.name);
    }
    const result = envelope.payload.type === "response" ? envelope.payload.result : undefined;
    if (result?.type === "effects/v1:outcome") {
      assert.equal(cronch.effectsVerifyOutcome(result), true, vector.name);
      const secret = { Ed25519: unhex(vector.secret_key.Ed25519) };
      assert.equal(cronch.effectsOutcomeOf(result).runner, cronch.publicKey(secret), vector.name);
    }
  }
});

test("effects/v1 exchange vectors accept only the run's own signed outcome", () => {
  for (const vector of vectors.filter((v) => v.kind === "exchange")) {
    const request = cronch.decodeEnvelope(unhex(vector.request));
    const response = cronch.decodeEnvelope(unhex(vector.hex));
    if (!vector.valid) {
      rejected(() => cronch.effectsAccept(request, response));
      continue;
    }
    const accepted = cronch.effectsAccept(request, response);
    if (accepted === undefined) {
      assert.equal(unchecked(response.payload).result.type, "failure", vector.name);
    } else {
      assert.equal(cronch.effectsVerifyOutcome(accepted), true, vector.name);
    }
  }
});

test("effects/v1 transcript vectors decode, re-encode and have their heads", () => {
  for (const vector of vectors.filter((v) => v.kind === "transcript")) {
    const entries: Uint8Array[] = vector.entries.map(unhex);
    if (!vector.valid) {
      rejected(() => cronch.effectsTranscriptHead(entries));
      continue;
    }
    for (const entry of entries) {
      assert.deepEqual(cronch.effectsEncodeEntry(cronch.effectsDecodeEntry(entry)), entry);
    }
    const head = cronch.effectsTranscriptHead(entries);
    assert.equal(head.size, BigInt(vector.head.size), vector.name);
    assert.equal(hex(head.root), vector.head.root, vector.name);
  }
});

test("a runner signs an outcome whose transcript head the principal recomputes", () => {
  const principal = { Ed25519: bytes(32, 1) };
  const runner = { Ed25519: bytes(32, 2) };
  const runnerKey = cronch.publicKey(runner);
  const program = cronch.hashOf(utf8("a program"));
  const run = {
    program,
    input: "https://example.com/",
    grant: [{ signature: cronch.hashOf(utf8("http")), operations: ["get"], executor: runnerKey }],
  };
  const request: Envelope = cronch.effectsRunEnvelope(run, bytes(16), principal, runnerKey);
  assert.deepEqual(cronch.effectsRunOf(request), run);
  assert.equal(cronch.verifyEnvelope(request, [runnerKey]), cronch.publicKey(principal));

  const trace: EffectsEntryData[] = [
    { type: "effects/v1:started", run: cronch.requestHash(request), program, input: run.input },
    { type: "effects/v1:requested", signature: run.grant[0]!.signature, operation: "get", args: run.input },
    { type: "effects/v1:answered", response: "<p>Example Domain</p>" },
    { type: "effects/v1:halted", result: "<p>Example Domain</p>" },
  ];
  const transcript = cronch.effectsTranscriptHead(trace.map(cronch.effectsEncodeEntry));
  const outcome = cronch.effectsSignOutcome(
    {
      request: cronch.requestHash(request),
      program,
      end: { result: "<p>Example Domain</p>" },
      transcript,
      spent: { "effects/v1:steps": 2n, "effects/v1:requests": 1n },
    },
    runner,
  );
  const response: Envelope = {
    ...request,
    nonce: bytes(16, 16),
    ext: {},
    required: [],
    payload: { type: "response", request: cronch.requestHash(request), result: outcome },
  };
  const accepted = cronch.effectsAccept(request, response);
  assert.ok(accepted !== undefined);
  const data = cronch.effectsOutcomeOf(accepted);
  assert.equal(data.runner, runnerKey);
  assert.deepEqual(data.transcript, transcript);
  assert.equal(data.transcript.size, 4n);
  assert.deepEqual(data.spent, { "effects/v1:requests": 1n, "effects/v1:steps": 2n });

  // One response changed: the head the principal recomputes no longer matches the signed one.
  const altered = trace.map((e) =>
    e.type === "effects/v1:answered" ? { ...e, response: "<p>Other</p>" } : e,
  );
  const recomputed = cronch.effectsTranscriptHead(altered.map(cronch.effectsEncodeEntry));
  assert.notDeepEqual(recomputed.root, data.transcript.root);
});

test("a grant out of order, or an operation that isn't an operation name, is refused", () => {
  const secret = { Ed25519: bytes(32, 1) };
  const key = cronch.publicKey(secret);
  const [a, b] = [cronch.hashOf(utf8("a")), cronch.hashOf(utf8("b"))];
  const run = (grant: unknown) => () =>
    cronch.effectsRunEnvelope(unchecked({ program: a, input: 0, grant }), bytes(16), secret, key);
  const get = (signature: string) => ({ signature, operations: ["get"], executor: key });
  const refused = (f: () => unknown) => {
    try {
      f();
      return false;
    } catch (e) {
      assert.ok(e instanceof TypeError);
      return true;
    }
  };
  // Exactly one of the two orders is ascending, and a signature named twice is never.
  assert.equal(refused(run([get(a), get(b)])) !== refused(run([get(b), get(a)])), true);
  assert.equal(refused(run([get(a), get(a)])), true);
  assert.throws(run([{ signature: a, operations: ["head", "get"], executor: key }]), TypeError);
  assert.throws(run([{ signature: a, operations: ["GET"], executor: key }]), TypeError);
  assert.throws(run([{ signature: a, operations: [], executor: key }]), TypeError);
});
