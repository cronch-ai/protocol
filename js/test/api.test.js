import assert from "node:assert/strict";
import { test } from "node:test";
import * as cronch from "./cronch.js";

const utf8 = (s) => new TextEncoder().encode(s);
const byDigest = (x, y) => Buffer.compare(cronch.parseHash(x), cronch.parseHash(y));
const nonce = new Uint8Array(16).map((_, i) => i);

function thrown(f) {
  try {
    f();
  } catch (e) {
    return e;
  }
  assert.fail("nothing thrown");
}

const family = { type: "language_family", name: "example", forms: "form = any\n" };
const language = { type: "language", family: cronch.contentHash(family), prelude: { type: "example/prelude" } };
const goal = {
  type: "goal",
  language: cronch.contentHash(language),
  spec: { type: "example/text", text: "∀ (a b : Nat), a + b = b + a" },
};

function solve(fields = {}) {
  return {
    type: "envelope",
    nonce,
    payload: { type: "solve", goal },
    ext: {},
    required: [],
    ...fields,
  };
}

test("an object round-trips through its structure", () => {
  const bytes = cronch.encodeObject(goal);
  assert.ok(bytes instanceof Uint8Array);
  assert.deepEqual(cronch.decodeObject(bytes), goal);
  assert.equal(cronch.contentHash(goal), cronch.hashOf(bytes));
});

test("a link in a form is written { \"/\": hash }, and its keys come in canonical order", () => {
  const cited = cronch.contentHash(goal);
  const construction = {
    type: "construction",
    term: { type: "example/text", text: "rfl", links: [["goal", { "/": cited }]] },
  };
  const decoded = cronch.decodeObject(cronch.encodeObject(construction));
  assert.deepEqual(decoded, construction);
  // Shorter keys first, then bytewise.
  assert.deepEqual(Object.keys(decoded.term), ["text", "type", "links"]);
  const changed = { ...construction, term: { ...construction.term, links: [] } };
  assert.notEqual(cronch.contentHash(changed), cronch.contentHash(construction));
});

test("an envelope round-trips through its structure", () => {
  const envelope = solve({
    ext: { "b/v1": utf8("x"), "deadline/v1": utf8("y"), "a/v1": utf8("z") },
    required: ["a/v1", "c/v1:part", "deadline/v1"],
  });
  const bytes = cronch.encodeEnvelope(envelope);
  const decoded = cronch.decodeEnvelope(bytes);
  assert.deepEqual(decoded, envelope);
  const required = cronch.withRequirement(cronch.withRequirement(envelope, "b/v1"), "b/v1");
  assert.deepEqual(required.required, ["a/v1", "b/v1", "c/v1:part", "deadline/v1"]);
  assert.equal(cronch.requestHash(decoded), cronch.hashOf(bytes));

  const response = {
    ...solve(),
    payload: {
      type: "response",
      request: cronch.requestHash(envelope),
      result: { type: "failure", reason: "deadline/v1:expired", detail: utf8("late") },
    },
  };
  assert.deepEqual(cronch.decodeEnvelope(cronch.encodeEnvelope(response)), response);
  const bare = {
    ...response,
    payload: { ...response.payload, result: { type: "failure", reason: "refused" } },
  };
  const result = cronch.decodeEnvelope(cronch.encodeEnvelope(bare)).payload.result;
  assert.deepEqual(result, { type: "failure", reason: "refused" });
  assert.ok(!("detail" in result));
});

test("an extension's call and result round-trip, their fields opaque", () => {
  const call = solve({
    payload: {
      type: "a/v1:look_up",
      key: utf8("k"),
      options: { depth: 2n, tags: ["x"], limit: 2n ** 64n - 1n },
    },
  });
  assert.deepEqual(cronch.decodeEnvelope(cronch.encodeEnvelope(call)), call);
  const small = { ...call, payload: { type: "a/v1:ping", n: 7 } };
  assert.equal(cronch.decodeEnvelope(cronch.encodeEnvelope(small)).payload.n, 7n);

  const response = solve({
    payload: {
      type: "response",
      request: cronch.requestHash(call),
      result: { type: "a/v1:found", hashes: [cronch.hashOf(utf8("x"))] },
    },
  });
  assert.deepEqual(cronch.decodeEnvelope(cronch.encodeEnvelope(response)), response);

  for (const payload of [
    { type: "a/v1:Ping" },
    { type: "a/v1" },
    { type: "a/v1:ping", n: -1 },
    { type: "a/v1:ping", n: 0.5 },
    { type: "a/v1:ping", n: true },
    { type: "a/v1:ping", n: null },
  ]) {
    assert.throws(() => cronch.encodeEnvelope(solve({ payload })), TypeError, payload.type);
  }
});

test("encoding refuses what the protocol does not allow", () => {
  for (const envelope of [
    solve({ nonce: new Uint8Array(15) }),
    solve({ required: ["a/v1"] }),
    solve({ ext: { "a/v1": utf8("x"), "b/v1": utf8("y") }, required: ["b/v1", "a/v1"] }),
    solve({ required: ["a/v1:x", "a/v1:x"] }),
    solve({ ext: { "not a namespace": utf8("x") } }),
    {
      ...solve(),
      payload: {
        type: "response",
        request: cronch.hashOf(utf8("x")),
        result: { type: "failure", reason: "no such reason" },
      },
    },
    {
      ...solve(),
      payload: {
        type: "response",
        request: cronch.hashOf(utf8("x")),
        result: { type: "failure", reason: "refused", detail: new Uint8Array() },
      },
    },
  ]) {
    const e = thrown(() => cronch.encodeEnvelope(envelope));
    assert.equal(e.name, "CronchError");
    assert.equal(e.kind, "invalid");
  }
  const invalid = { ...goal, spec: { type: "" } };
  assert.throws(() => cronch.encodeObject(invalid), { name: "CronchError" });
  assert.throws(() => cronch.contentHash(invalid), { name: "CronchError" });
});

test("a structure of the wrong shape is a TypeError", () => {
  for (const bad of [
    null,
    "goal",
    { ...goal, type: "envelope" },
    { ...goal, spec: -1 },
    { ...goal, language: 4 },
    { ...goal, spec: { type: "\ud800" } },
    { ...goal, language: "bafyrei00" },
    { ...goal, spec: { "/": "bafyrei00" } },
    { ...goal, lnguage: goal.language },
  ]) {
    assert.throws(() => cronch.encodeObject(bad), TypeError, JSON.stringify(bad));
  }
  assert.throws(() => cronch.encodeEnvelope(solve({ nonce: [0, 1, 2] })), TypeError);
  const reply = { type: "reply", request: cronch.hashOf(nonce), result: { type: "not_found" } };
  assert.throws(() => cronch.encodeEnvelope(solve({ payload: reply })), TypeError);
  const typo = { type: "failure", reason: "refused", detial: utf8("late") };
  const response = { type: "response", request: cronch.hashOf(nonce), result: typo };
  assert.throws(() => cronch.encodeEnvelope(solve({ payload: response })), TypeError);
});

test("a cyclic structure is a TypeError, however often it is passed", () => {
  const cyclic = { ...goal, spec: { type: "example/text" } };
  cyclic.spec.self = cyclic;
  for (let i = 0; i < 1000; i++) {
    assert.throws(() => cronch.encodeObject(cyclic), TypeError);
  }
  assert.equal(cronch.decodeObject(cronch.encodeObject(goal)).language, goal.language);
});

test("hashes", () => {
  const text = cronch.hashOf(new Uint8Array());
  assert.equal(text, "bafyreihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku");
  const digest = cronch.parseHash(text);
  assert.equal(digest.length, 32);
  assert.equal(cronch.formatHash(digest), text);
  assert.throws(() => cronch.parseHash(text.toUpperCase()), TypeError);
  assert.throws(() => cronch.parseHash(text.slice(0, -1)), TypeError);
  assert.throws(() => cronch.formatHash(new Uint8Array(31)), TypeError);
});
