// The node as an effects/v1 requester: it sends a run to a runner, accepts only that run's signed
// outcome, and checks a transcript against the head the outcome signs. The runner here is a test
// double that answers every run with a fixed trace, honestly or with one thing wrong.

import assert from "node:assert/strict";
import http from "node:http";
import { randomBytes } from "node:crypto";
import { test } from "node:test";
import * as cronch from "cronch-protocol";
import type { EffectsEntryData, EffectsOutcomeFields, EffectsRunData, Envelope, Outcome } from "cronch-protocol";
import { checkTranscript, newKey, run } from "../node.ts";
import type { Key, Ran, Use } from "../node.ts";

const utf8 = (text: string) => new TextEncoder().encode(text);
// Any hashes will do: the requester compares them, it doesn't read what they name.
const http_ = cronch.hashOf(utf8("an effect signature with the operation get"));
const program = cronch.hashOf(utf8("a program that GETs its input and halts with the page"));
const page = "<p>Example Domain</p>";
const uses: Use[] = [{ signature: http_, operations: ["get"] }];

/** A run of `program` on https://example.com/ that may GET from `runner` itself. */
const runOf = (runner: Key): EffectsRunData => ({
  program,
  input: "https://example.com/",
  grant: [{ signature: http_, operations: ["get"], executor: runner.public }],
});

/** The trace an honest runner records for a run of `program`: one GET, then halt with the page. */
function honestTrace(request: Envelope): EffectsEntryData[] {
  const data = cronch.effectsRunOf(request)!;
  return [
    { type: "effects/v1:started", run: cronch.requestHash(request), program: data.program, input: data.input },
    { type: "effects/v1:requested", signature: http_, operation: "get", args: data.input },
    { type: "effects/v1:answered", response: page },
    { type: "effects/v1:halted", result: page },
  ];
}

interface Runner {
  /** The entries it recorded for a run, as it would serve them. */
  trace: (request: Envelope) => EffectsEntryData[];
  /** The outcome fields it signs, given the honest ones. */
  outcome: (fields: EffectsOutcomeFields) => EffectsOutcomeFields;
  /** Who signs the outcome. */
  signer: (runner: Key) => Key;
}

const honest: Runner = { trace: honestTrace, outcome: (f) => f, signer: (r) => r };

/**
 * A runner at `key` that answers every run as `runner` says, and keeps each run's entries, as
 * encoded, by request hash. Its responses are signed by `key`.
 */
async function runner(key: Key, runner: Runner) {
  const entries = new Map<string, Uint8Array[]>();
  const server = http.createServer(async (request, response) => {
    const parts: Buffer[] = [];
    for await (const part of request) parts.push(part);
    const received = cronch.decodeEnvelope(new Uint8Array(Buffer.concat(parts)));
    const hash = cronch.requestHash(received);
    const encoded = runner.trace(received).map((e) => cronch.effectsEncodeEntry(e));
    entries.set(hash, encoded);
    const fields = runner.outcome({
      request: hash,
      program: cronch.effectsRunOf(received)!.program,
      end: { result: page },
      transcript: cronch.effectsTranscriptHead(encoded),
      spent: {},
    });
    const result: Outcome = cronch.effectsSignOutcome(fields, runner.signer(key).secret);
    const reply: Envelope = {
      type: "envelope",
      nonce: randomBytes(16),
      payload: { type: "response", request: hash, result },
      ext: {},
      required: [],
    };
    const signed = cronch.signEnvelope(reply, key.secret, null, false);
    response.writeHead(200, { "content-type": "application/cbor" }).end(cronch.encodeEnvelope(signed));
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  const address = server.address() as { port: number };
  return {
    peer: { url: `http://127.0.0.1:${address.port}/`, key: key.public },
    entries: (ran: Ran) => entries.get(cronch.requestHash(ran.request))!,
    close: () => server.close(),
  };
}

/** `body` run against a runner at a fresh key that behaves as `behaviour`. */
async function against(behaviour: Runner, body: (a: Key, b: Awaited<ReturnType<typeof runner>>, bKey: Key) => Promise<void>) {
  const bKey = newKey();
  const b = await runner(bKey, behaviour);
  try {
    await body(newKey(), b, bKey);
  } finally {
    b.close();
  }
}

test("A runs a program on B and checks the transcript against the head B signs", () =>
  against(honest, async (a, b, bKey) => {
    const ran = await run(a, b.peer, runOf(bKey));
    assert.ok("outcome" in ran);
    assert.deepEqual(ran.outcome.end, { result: page });
    assert.equal(ran.outcome.transcript.size, 4n);
    const entries = checkTranscript(ran, uses, b.entries(ran));
    assert.deepEqual(
      entries.map((e) => e.type),
      ["effects/v1:started", "effects/v1:requested", "effects/v1:answered", "effects/v1:halted"],
    );
  }));

test("A rejects an outcome of another program, signed by another key, or naming another runner", async () => {
  const impostor = newKey();
  const cases: [string, Runner, RegExp][] = [
    ["another program", { ...honest, outcome: (f) => ({ ...f, program: cronch.hashOf(utf8("x")) }) }, /another program/],
    ["another request", { ...honest, outcome: (f) => ({ ...f, request: program }) }, /another request/],
    ["signed by another runner", { ...honest, signer: () => impostor }, /names another runner/],
  ];
  for (const [name, behaviour, error] of cases) {
    await against(behaviour, async (a, b, bKey) => {
      await assert.rejects(run(a, b.peer, runOf(bKey)), error, name);
    });
  }
});

test("A rejects a transcript that isn't the one signed, or that the grant doesn't allow", async () => {
  // Each runner signs the head of the entries it serves, except the first, which serves entries
  // other than those it signed.
  const swapped = (from: EffectsEntryData["type"], to: (e: EffectsEntryData) => EffectsEntryData) => (r: Envelope) =>
    honestTrace(r).map((e) => (e.type === from ? to(e) : e));
  const cases: [string, Runner, (b: Uint8Array[]) => Uint8Array[], RegExp][] = [
    [
      "an answer changed after signing",
      honest,
      (entries) => [entries[0]!, entries[1]!, cronch.effectsEncodeEntry({ type: "effects/v1:answered", response: "<p>Other</p>" }), entries[3]!],
      /aren't the transcript the outcome signs/,
    ],
    [
      "a request of an operation the use doesn't have",
      { ...honest, trace: swapped("effects/v1:requested", (e) => ({ ...e, operation: "put" })) },
      (e) => e,
      /requests put of .*, outside the goal or the grant/,
    ],
    [
      "a request of a signature the goal doesn't have",
      { ...honest, trace: swapped("effects/v1:requested", (e) => ({ ...e, signature: program })) },
      (e) => e,
      /requests get of .*, outside the goal or the grant/,
    ],
    [
      "another run's transcript",
      { ...honest, trace: swapped("effects/v1:started", (e) => ({ ...e, run: program })) },
      (e) => e,
      /doesn't start this run/,
    ],
    [
      "a halt with another result than the outcome's",
      { ...honest, trace: swapped("effects/v1:halted", () => ({ type: "effects/v1:halted", result: "other" })) },
      (e) => e,
      /doesn't end as the outcome says/,
    ],
    [
      "two requests with no answer between them",
      { ...honest, trace: swapped("effects/v1:answered", (e) => ({ type: "effects/v1:requested", signature: http_, operation: "get", args: "https://example.com/" })) },
      (e) => e,
      /requested out of order/,
    ],
  ];
  for (const [name, behaviour, served, error] of cases) {
    await against(behaviour, async (a, b, bKey) => {
      const ran = await run(a, b.peer, runOf(bKey));
      assert.ok("outcome" in ran, name);
      assert.throws(() => checkTranscript(ran, uses, served(b.entries(ran))), error, name);
    });
  }
});

test("A checks the grant against the run's own grant, not the goal's uses alone", () =>
  against(honest, async (a, b, bKey) => {
    // The goal's use names `get`, but this run's grant gives no permission for the signature.
    const narrow = { ...runOf(bKey), grant: [] };
    const ran = await run(a, b.peer, narrow);
    assert.ok("outcome" in ran);
    assert.throws(() => checkTranscript(ran, uses, b.entries(ran)), /outside the goal or the grant/);
  }));
