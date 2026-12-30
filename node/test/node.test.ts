// Two reference nodes talking over HTTP on this machine, and a hostile one that a requester must
// catch. Run with `npm test` in node/.

import assert from "node:assert/strict";
import fs from "node:fs";
import http from "node:http";
import { randomBytes } from "node:crypto";
import { test } from "node:test";
import * as cronch from "cronch-protocol";
import type { CronchObject, Envelope, Outcome } from "cronch-protocol";
import { answer, call, newKey, put, send, serve, signatureRequired, wellKnown } from "../node.ts";
import type { Construction, Goal, Key, Node } from "../node.ts";

// Any language will do: the node relays goals and constructions, it doesn't read them.
const language = cronch.contentHash(cronch.combinatorsLanguage());
const source = (text: string) => ({ type: "lean4/source", release: "4.35.0", text, links: [] });
const goal: Goal = { type: "goal", language, spec: source("2 + 2 = 4") };
const proof: Construction = { type: "construction", term: source("by decide") };

/** A node that solves `goal` with `proof`, and keeps what it answers for `fetch`. */
function solver(key = newKey()): Node {
  const node: Node = {
    key,
    objects: new Map(),
    solve: (asked) => {
      if (cronch.contentHash(asked) !== cronch.contentHash(goal)) return undefined;
      put(node, proof);
      return proof;
    },
  };
  return node;
}

async function started(node: Node) {
  const served = await serve(node);
  return { peer: { url: served.url, key: node.key.public }, close: served.close };
}

test("A asks B to solve a goal, then fetches the construction by its hash", async () => {
  const a = newKey();
  const b = await started(solver());
  try {
    const solved = await call(a, b.peer, { type: "solve", goal });
    assert.deepEqual(solved, proof);
    const hash = cronch.contentHash(proof);
    assert.deepEqual(await call(a, b.peer, { type: "fetch", hash }), proof);
  } finally {
    b.close();
  }
});

test("B answers a goal it can't solve `unsolved`, and an unknown hash `not_found`", async () => {
  const a = newKey();
  const b = await started(solver());
  try {
    const other: Goal = { ...goal, spec: source("2 + 2 = 5") };
    assert.deepEqual(await call(a, b.peer, { type: "solve", goal: other }), {
      type: "failure",
      reason: "unsolved",
    });
    const hash = cronch.contentHash(other);
    assert.deepEqual(await call(a, b.peer, { type: "fetch", hash }), { type: "not_found" });
  } finally {
    b.close();
  }
});

test("B answers an extension call it doesn't implement `unsupported`, naming the namespace", async () => {
  const a = newKey();
  const b = await started(solver());
  try {
    const result = await call(a, b.peer, { type: "reuse/v1:lookup", goal: "x" });
    assert.equal(result.type, "failure");
    assert.deepEqual(cronch.notUnderstood(result), ["reuse/v1"]);
  } finally {
    b.close();
  }
});

/** The envelope `bytes` that `node` answers 200 with, decoded. */
async function answered(node: Node, bytes: Uint8Array): Promise<Envelope> {
  const reply = await answer(node, bytes);
  assert.equal(reply.status, 200);
  return cronch.decodeEnvelope((reply as { body: Uint8Array }).body);
}

const envelope = (payload: Envelope["payload"], required: string[] = []): Envelope => ({
  type: "envelope",
  nonce: randomBytes(16),
  payload,
  ext: {},
  required,
});

test("B's solve sees who signed the call, and refuses an unsigned one `signed/v1:required`", async () => {
  const signers: (string | undefined)[] = [];
  const b = solver();
  const solves = b.solve;
  b.solve = (asked, signer) => {
    signers.push(signer);
    return signer ? solves(asked, signer) : signatureRequired;
  };
  const a = newKey();
  const served = await started(b);
  try {
    assert.deepEqual(await call(a, served.peer, { type: "solve", goal }), proof);
  } finally {
    served.close();
  }
  const unsigned = await answered(b, cronch.encodeEnvelope(envelope({ type: "solve", goal })));
  assert.deepEqual((unsigned.payload as { result: Outcome }).result, {
    type: "failure",
    reason: "signed/v1:required",
  });
  assert.deepEqual(signers, [a.public, undefined]);
});

test("B answers an unsigned call too, signed by its own key for no audience", async () => {
  const b = solver();
  const response = await answered(b, cronch.encodeEnvelope(envelope({ type: "solve", goal })));
  assert.equal(cronch.verifyEnvelope(response, []), b.key.public);
  assert.equal(cronch.signedOf(response)?.audience, undefined);
});

test("B answers http.md's table: 400 for what it discards, 202 for a message that isn't a call", async () => {
  const b = solver();
  assert.equal((await answer(b, Uint8Array.of(0xa0))).status, 400); // not an envelope
  const signedForSomeoneElse = cronch.signEnvelope(
    envelope({ type: "fetch", hash: cronch.contentHash(proof) }),
    newKey().secret,
    newKey().public,
    false,
  );
  assert.equal((await answer(b, cronch.encodeEnvelope(signedForSomeoneElse))).status, 400);
  assert.equal((await answer(b, cronch.encodeEnvelope(envelope(proof)))).status, 202);
});

test("B serves its descriptor: its endpoint, its extensions, its key and 16 MiB", async () => {
  const b: Node = { key: newKey(), objects: new Map(), solve: () => undefined };
  const served = await serve(b);
  try {
    const answered = await fetch(new URL(wellKnown, served.url));
    assert.equal(answered.status, 200);
    assert.equal(answered.headers.get("content-type"), "application/cbor");
    assert.deepEqual(cronch.decodeDescriptor(new Uint8Array(await answered.arrayBuffer())), {
      endpoint: served.url,
      versions: [1n],
      extensions: ["budget/v1", "deadline/v1", "jobs/v1", "signed/v1"],
      languages: [],
      keys: [b.key.public],
      max_message_bytes: 16777216n,
    });
  } finally {
    served.close();
  }
});

test("B answers a call requiring an extension it doesn't implement `unsupported`", async () => {
  const b = solver();
  const required: Envelope = {
    ...envelope({ type: "solve", goal }),
    ext: { "example/v1": cronch.encodeCbor({}) },
    required: ["example/v1"],
  };
  const response = await answered(b, cronch.encodeEnvelope(required));
  assert.equal(response.payload.type, "response");
  const result = (response.payload as { result: Outcome }).result;
  assert.deepEqual(cronch.notUnderstood(result), ["example/v1"]);
});

test("B answers `deadline/v1:expired` once a call's deadline elapses, and the result if it comes first", async () => {
  let slow = false;
  const b: Node = {
    key: newKey(),
    objects: new Map(),
    solve: () => (slow ? new Promise((resolve) => setTimeout(() => resolve(proof), 1000)) : proof),
  };
  const resultFor = async (timeout: bigint) => {
    const call = cronch.withDeadline(envelope({ type: "solve", goal }), timeout, true);
    const response = await answered(b, cronch.encodeEnvelope(call));
    return (response.payload as { result: Outcome }).result;
  };
  assert.deepEqual(await resultFor(50n), proof);
  slow = true;
  const started = Date.now();
  assert.deepEqual(await resultFor(50n), { type: "failure", reason: "deadline/v1:expired" });
  assert.ok(Date.now() - started < 500);
});

test("B answers a solve that offers jobs with a job, whose poll gives the head, only to its signer", async () => {
  const b = solver();
  const { peer, close } = await started(b);
  try {
    const a = newKey();
    const solve = cronch.offerJobs(envelope({ type: "solve", goal }));
    const response = await send(a, peer, cronch.signEnvelope(solve, a.secret, peer.key, false));
    const job = cronch.jobResultOf((response.payload as { result: Outcome }).result);
    assert.equal(job?.kind, "job");
    const id = (job as { id: Uint8Array }).id;
    const polled = cronch.jobResultOf(await call(a, peer, cronch.jobCall({ kind: "poll", job: id })));
    assert.deepEqual(polled, { kind: "finished", head: cronch.contentHash(proof) });
    assert.deepEqual(await call(a, peer, { type: "fetch", hash: cronch.contentHash(proof) }), proof);
    // Another key's poll finds no such job.
    const other = await call(newKey(), peer, cronch.jobCall({ kind: "poll", job: id }));
    assert.deepEqual(other, { type: "failure", reason: "jobs/v1:unknown_job" });
  } finally {
    close();
  }
});

test("B's cancelled job is done, with the failure `unsolved` if it had no result", async () => {
  const b: Node = { key: newKey(), objects: new Map(), solve: () => new Promise(() => {}) };
  const { peer, close } = await started(b);
  try {
    const a = newKey();
    const solve = cronch.offerJobs(envelope({ type: "solve", goal }));
    const response = await send(a, peer, cronch.signEnvelope(solve, a.secret, peer.key, false));
    const id = (cronch.jobResultOf((response.payload as { result: Outcome }).result) as { id: Uint8Array }).id;
    const poll = async (kind: "poll" | "cancel") => cronch.jobResultOf(await call(a, peer, cronch.jobCall({ kind, job: id })));
    assert.deepEqual(await poll("poll"), { kind: "running" });
    const done = { kind: "failed", failure: { type: "failure", reason: "unsolved" } };
    assert.deepEqual(await poll("cancel"), done);
    assert.deepEqual(await poll("poll"), done);
  } finally {
    close();
  }
});

/** A server that answers every call with `respond(call)`, signed by `key`. */
async function hostile(key: Key, respond: (request: Envelope) => Envelope["payload"]) {
  const server = http.createServer(async (request, response) => {
    const parts: Buffer[] = [];
    for await (const part of request) parts.push(part);
    const received = cronch.decodeEnvelope(new Uint8Array(Buffer.concat(parts)));
    const reply = cronch.signEnvelope(envelope(respond(received)), key.secret, null, false);
    response.writeHead(200, { "content-type": "application/cbor" }).end(cronch.encodeEnvelope(reply));
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  const address = server.address() as { port: number };
  return { url: `http://127.0.0.1:${address.port}/`, close: () => server.close() };
}

const answering = (request: Envelope, result: Outcome): Envelope["payload"] => ({
  type: "response",
  request: cronch.requestHash(request),
  result,
});

test("A rejects a response that isn't signed by the peer, doesn't answer its call, or isn't permitted", async () => {
  const a = newKey();
  const b = newKey();
  const impostor = newKey();
  const goalObject: CronchObject = goal;
  const cases: [string, Key, (request: Envelope) => Envelope["payload"], RegExp][] = [
    ["signed by another key", impostor, (r) => answering(r, proof), /isn't signed by the peer's key/],
    [
      "answering another call",
      b,
      () => ({ type: "response", request: cronch.contentHash(goal), result: proof }),
      /doesn't answer this call/,
    ],
    ["a goal for a solve", b, (r) => answering(r, goalObject), /doesn't permit the result goal/],
  ];
  for (const [name, signer, respond, error] of cases) {
    const server = await hostile(signer, respond);
    try {
      await assert.rejects(call(a, { url: server.url, key: b.public }, { type: "solve", goal }), error, name);
    } finally {
      server.close();
    }
  }
});

test("A rejects a fetched object whose hash isn't the one it asked for", async () => {
  const a = newKey();
  const b = newKey();
  const server = await hostile(b, (r) => answering(r, { type: "construction", term: source("sorry") }));
  try {
    const hash = cronch.contentHash(proof);
    await assert.rejects(call(a, { url: server.url, key: b.public }, { type: "fetch", hash }), /isn't the one asked for/);
  } finally {
    server.close();
  }
});

const sorted = { type: "definition" as const, language, body: source("def Sorted ...") };
const sortedGoal: Goal = {
  type: "goal",
  language,
  spec: { ...source("Sorted (sort l)"), links: [{ "/": cronch.contentHash(sorted) }] },
};

test("B keeps what a solve carries, and A fetches it from B by its hash", async () => {
  const a = newKey();
  const b = await started(solver());
  try {
    const carrying = { type: "solve" as const, goal: sortedGoal, objects: [sorted] };
    assert.deepEqual(await call(a, b.peer, carrying), { type: "failure", reason: "unsolved" });
    for (const object of [sorted, sortedGoal]) {
      const hash = cronch.contentHash(object);
      assert.deepEqual(await call(a, b.peer, { type: "fetch", hash }), object);
    }
  } finally {
    b.close();
  }
});

test("B answers `missing` with the definition a goal links, and A resends it", async () => {
  const a = newKey();
  const b = await started(solver());
  try {
    const bare = await call(a, b.peer, { type: "solve", goal: sortedGoal });
    assert.equal(bare.type === "failure" && bare.reason, "missing");
    assert.deepEqual(cronch.lacks(bare), [cronch.contentHash(sorted)]);
    const carrying = { type: "solve" as const, goal: sortedGoal, objects: [sorted] };
    assert.deepEqual(await call(a, b.peer, carrying), { type: "failure", reason: "unsolved" });
  } finally {
    b.close();
  }
});

test("B names only links it can see: G links sort, which links Sorted", async () => {
  const a = newKey();
  const b = await started(solver());
  const sort = {
    type: "definition" as const,
    language,
    body: { ...source("def sort ..."), links: [{ "/": cronch.contentHash(sorted) }] },
  };
  const g: Goal = { type: "goal", language, spec: { ...source("sort (sort l) = sort l"), links: [{ "/": cronch.contentHash(sort) }] } };
  const lacks = async (objects: CronchObject[]) =>
    cronch.lacks(await call(a, b.peer, objects.length ? { type: "solve", goal: g, objects } : { type: "solve", goal: g }));
  try {
    assert.deepEqual(await lacks([]), [cronch.contentHash(sort)]);
    assert.deepEqual(await lacks([sort]), [cronch.contentHash(sorted)]);
    const both = [sort, sorted].sort((x, y) =>
      Buffer.compare(cronch.parseHash(cronch.contentHash(x)), cronch.parseHash(cronch.contentHash(y))),
    );
    assert.deepEqual(await lacks(both), undefined);
  } finally {
    b.close();
  }
});

test("B never hides an answer behind `missing`", async () => {
  const a = newKey();
  const node = solver();
  node.solve = () => proof;
  const b = await started(node);
  try {
    assert.deepEqual(await call(a, b.peer, { type: "solve", goal: sortedGoal }), proof);
  } finally {
    b.close();
  }
});

test("A rejects a `missing` failure without a detail", async () => {
  const a = newKey();
  const b = newKey();
  const server = await hostile(b, (r) => answering(r, { type: "failure", reason: "missing" }));
  try {
    await assert.rejects(call(a, { url: server.url, key: b.public }, { type: "solve", goal }), /without a detail/);
  } finally {
    server.close();
  }
});

test("B discards a solve carrying an object its goal doesn't reach, and keeps nothing", async () => {
  const b = solver();
  const vectors = JSON.parse(fs.readFileSync(new URL("../../vectors/messages.json", import.meta.url), "utf8"));
  const unreached = vectors.vectors.find((v: { name: string }) => v.name === "solve carrying an object its goal doesn't reach");
  assert.equal((await answer(b, Buffer.from(unreached.hex, "hex"))).status, 400);
  assert.equal(b.objects.size, 0);
  const carrying = envelope({ type: "solve", goal: sortedGoal, objects: [proof] });
  assert.throws(() => cronch.encodeEnvelope(carrying));
});

test("B's answer carries what its construction reaches, but nothing the goal reaches", async () => {
  const lemma = { type: "definition" as const, language, body: source("def lemma ...") };
  const helper = {
    type: "definition" as const,
    language,
    body: { ...source("def helper ... lemma"), links: [{ "/": cronch.contentHash(lemma) }] },
  };
  const links = [helper, sorted].map((o) => ({ "/": cronch.contentHash(o) }));
  const answered: Construction = { type: "construction", term: { ...source("helper sorted"), links } };
  const b = { ...solver(), solve: () => answered };
  for (const object of [lemma, helper, sorted]) put(b, object);
  const request = envelope({ type: "solve", goal: sortedGoal });
  const reply = await answer(b, cronch.encodeEnvelope(request));
  assert(reply.status === 200);
  const payload = cronch.decodeEnvelope(reply.body).payload as { objects?: CronchObject[] };
  const hashes = (objects: CronchObject[]) => objects.map((o) => cronch.contentHash(o)).sort();
  assert.deepEqual(hashes(payload.objects!), hashes([lemma, helper]));
});
