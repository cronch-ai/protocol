import assert from "node:assert/strict";
import { test } from "node:test";
import * as cronch from "./cronch.ts";
import { thrown, unchecked } from "./cronch.ts";
import type { CronchObject, Envelope, JobResultData, Payload } from "./cronch.ts";

const utf8 = (s: string) => new TextEncoder().encode(s);
const bytes = (n: number, from = 0) => new Uint8Array(n).map((_, i) => from + i);
const nonce = bytes(16);

const family: CronchObject = { type: "language_family", name: "example", forms: "form = any\n" };
const language: CronchObject = { type: "language", family: cronch.contentHash(family), prelude: { type: "example/prelude" } };
const goal: CronchObject = {
  type: "goal",
  language: cronch.contentHash(language),
  spec: { type: "example/text", text: "1 = 1" },
};

const envelope = (payload: Payload, fields: Partial<Envelope> = {}): Envelope => ({
  type: "envelope",
  nonce,
  payload,
  ext: {},
  required: [],
  ...fields,
});

const solve = envelope({ type: "solve", goal });

test("a deadline round-trips, and is required only when asked", () => {
  assert.equal(cronch.deadlineOf(solve), undefined);
  const advisory = cronch.withDeadline(solve, 30_000n, false);
  assert.equal(cronch.deadlineOf(advisory), 30_000n);
  assert.deepEqual(advisory.required, []);
  assert.deepEqual(Object.keys(advisory.ext), ["deadline/v1"]);
  assert.deepEqual(cronch.withDeadline(solve, 1n, true).required, ["deadline/v1"]);
  assert.equal(thrown(() => cronch.withDeadline(solve, 0n, false)).name, "TypeError");
});

test("a budget round-trips, and names the required units nobody counts", () => {
  const budget = { limits: { "budget/v1:calls": 3n, "x/v1:usd": 5n } };
  const sent = cronch.withBudget(solve, budget, false, ["x/v1:usd"]);
  assert.deepEqual(cronch.budgetOf(sent), budget);
  assert.deepEqual(sent.required, ["x/v1:usd"]);
  assert.deepEqual(cronch.budgetRequiredUnits(sent), ["x/v1:usd"]);
  const implemented = ["budget/v1", "x/v1"];
  assert.equal(cronch.unsupportedRequirements(sent, implemented, ["x/v1:usd"]), undefined);
  const unknown = cronch.unsupportedRequirements(sent, ["budget/v1"], []);
  assert.ok(unknown?.type === "failure");
  assert.equal(unknown.reason, "unsupported");
  assert.deepEqual(cronch.notUnderstood(unknown), ["x/v1:usd"]);
  assert.equal(thrown(() => cronch.withBudget(solve, budget, false, ["y/v1:eur"])).name, "TypeError");
  assert.equal(unchecked(cronch.budgetExhausted("budget/v1:calls", undefined)).reason, "budget/v1:exhausted");
});

test("an extension call's namespace is named unsupported like a requirement", () => {
  const ask = envelope({ type: "ab/v1:ask" } as Payload, { required: ["b/v1:x"] });
  assert.equal(cronch.unsupportedRequirements(ask, ["ab/v1", "b/v1"], ["b/v1:x"]), undefined);
  assert.deepEqual(cronch.notUnderstood(unchecked(cronch.unsupportedRequirements(ask, ["b/v1"], ["b/v1:x"]))), ["ab/v1"]);
  assert.deepEqual(cronch.notUnderstood(unchecked(cronch.unsupportedRequirements(ask, [], []))), ["ab/v1", "b/v1:x"]);
});

test("a solve offers jobs, and job calls and results round-trip", () => {
  assert.equal(cronch.jobsOffered(solve), false);
  const offered = cronch.offerJobs(cronch.withDeadline(solve, 5n, false));
  assert.equal(cronch.jobsOffered(offered), true);
  assert.equal(cronch.deadlineOf(offered), 5n);

  const job = bytes(16, 100);
  const poll = envelope(cronch.jobCall({ kind: "poll", job }));
  assert.deepEqual(cronch.jobCallOf(poll), { kind: "poll", job });
  assert.equal(cronch.jobCallOf(solve), undefined);

  const head = cronch.contentHash(goal);
  const results: JobResultData[] = [
    { kind: "job", id: job },
    { kind: "running" },
    { kind: "running", head },
    { kind: "finished", head },
    { kind: "failed", failure: { type: "failure", reason: "unsolved" } },
  ];
  for (const result of results) {
    const outcome = cronch.jobResult(result);
    assert.deepEqual(cronch.jobResultOf(outcome), result);
    const response = envelope({ type: "response", request: head, result: outcome });
    cronch.checkExtensions(response);
  }
  assert.equal(cronch.jobResultOf({ type: "not_found" }), undefined);
});

test("checkExtensions rejects data that doesn't match its extension", () => {
  cronch.checkExtensions(solve);
  const bad: Envelope = { ...solve, ext: { "deadline/v1": utf8("nope") } };
  assert.equal(thrown(() => cronch.checkExtensions(bad)).name, "CronchError");
  const badJob = envelope(unchecked({ type: "jobs/v1:poll", job: bytes(3) }));
  assert.equal(thrown(() => cronch.checkExtensions(badJob)).name, "CronchError");
});

test("a signed envelope verifies, for its audience only", () => {
  const secret = { "Ed25519": bytes(32, 1), "ML-DSA-65": bytes(32, 3) };
  const other = { "Ed25519": bytes(32, 2) };
  const key = cronch.publicKey(secret);
  const node = cronch.publicKey(other);
  // {"Ed25519": h'…' (32 bytes), "ML-DSA-65": h'…' (1952 bytes)}, as hex.
  assert.match(key, /^a267456432353531395820[0-9a-f]{64}694d4c2d4453412d36355907a0[0-9a-f]{3904}$/);
  assert.equal(thrown(() => cronch.publicKey(unchecked({}))).name, "TypeError");

  assert.equal(cronch.verifyEnvelope(solve, [node]), undefined);
  const signed = cronch.signEnvelope(solve, secret, node, true);
  assert.deepEqual(signed.required, ["signed/v1"]);
  assert.equal(cronch.signedOf(signed)!.key, key);
  assert.equal(cronch.signedOf(signed)!.audience, node);
  assert.equal(cronch.signedOf(signed)!.signature["Ed25519"]!.length, 64);
  assert.equal(cronch.signedOf(signed)!.signature["ML-DSA-65"]!.length, 3309);
  assert.equal(cronch.verifyEnvelope(signed, [node]), key);
  assert.equal(thrown(() => cronch.verifyEnvelope(signed, [key])).name, "CronchError");

  const tampered: Envelope = { ...signed, nonce: bytes(16, 9) };
  assert.equal(thrown(() => cronch.verifyEnvelope(tampered, [node])).name, "CronchError");

  const message = cronch.signedBytes(signed, key, node);
  assert.deepEqual(message.slice(0, 17), utf8("cronch/signed/v1\0"));
});

test("a signed check receipt verifies, and a changed one does not", () => {
  const secret = { "Ed25519": bytes(32, 1), "ML-DSA-65": bytes(32, 3) };
  const construction = cronch.contentHash({
    type: "construction",
    term: { type: "example/text", text: "rfl" },
  });
  const checker = cronch.contentHash({
    type: "construction",
    term: { type: "example/text", text: "accept t for g when t proves g" },
  });
  const receipt = cronch.signCheckReceipt(construction, cronch.contentHash(goal), checker, "passed", secret);
  assert.equal(receipt.type, "check_receipt");
  assert.equal(receipt.result, "passed");
  assert.deepEqual(cronch.decodeObject(cronch.encodeObject(receipt)), receipt);
  assert.equal(cronch.verifyCheckReceipt(receipt), cronch.publicKey(secret));

  const flipped: CronchObject = { ...receipt, result: "failed" };
  assert.equal(thrown(() => cronch.verifyCheckReceipt(flipped)).name, "CronchError");
  assert.equal(thrown(() => cronch.verifyCheckReceipt(goal)).name, "CronchError");
});

test("an inclusion proof is built from a chain and checked by the requester", () => {
  const construction: CronchObject = {
    type: "construction",
    term: { type: "example/text", text: "rfl", links: [["goal", { "/": cronch.contentHash(goal) }]] },
  };
  const root = cronch.contentHash(construction);
  const subject = cronch.contentHash(goal);
  const request = cronch.inclusionFetch(nonce, subject, root);
  assert.equal(cronch.inclusionRequestOf(request), root);
  assert.equal(cronch.inclusionRequestOf(solve), undefined);

  const response = envelope({
    type: "response",
    request: cronch.requestHash(request),
    result: goal,
  });
  assert.equal(cronch.included(request, response), false);
  const proven = cronch.withInclusionProof(response, [construction, goal]);
  cronch.checkExtensions(proven);
  assert.equal(cronch.included(request, proven), true);
  assert.equal(thrown(() => cronch.withInclusionProof(response, [goal, construction])).name, "TypeError");
});
