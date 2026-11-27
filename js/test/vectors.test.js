// Checks the package against every vector in vectors/.

"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { test } = require("node:test");
const cronch = require("..");

const dir = path.join(__dirname, "..", "..", "vectors");
const hex = (bytes) => Buffer.from(bytes).toString("hex");
const unhex = (s) => new Uint8Array(Buffer.from(s, "hex"));

function load(name) {
  return JSON.parse(fs.readFileSync(path.join(dir, name), "utf8")).vectors;
}

/** The error `f` throws, which must be a `CronchError`. */
function rejection(f) {
  try {
    f();
  } catch (e) {
    assert.equal(e.name, "CronchError", `not a CronchError: ${e}`);
    assert.ok(e instanceof Error);
    return e;
  }
  assert.fail("accepted");
}

test("every vector file is checked", () => {
  const files = fs.readdirSync(dir).filter((f) => f.endsWith(".json"));
  assert.deepEqual(files.sort(), ["cbor.json", "messages.json", "objects.json"]);
});

test("cbor.json", () => {
  for (const v of load("cbor.json")) {
    const bytes = unhex(v.hex);
    if (v.valid) {
      const value = cronch.decodeValue(bytes);
      assert.equal(hex(cronch.encodeValue(value)), v.hex, v.name);
    } else {
      assert.equal(rejection(() => cronch.decodeValue(bytes)).kind, "invalid", v.name);
    }
  }
});

test("objects.json", () => {
  for (const v of load("objects.json")) {
    const bytes = unhex(v.hex);
    if (v.valid) {
      const object = cronch.decodeObject(bytes);
      assert.equal(hex(cronch.encodeObject(object)), v.hex, `re-encoded: ${v.name}`);
      assert.equal(hex(cronch.objectHeader(object)), v.header, `header: ${v.name}`);
      assert.equal(cronch.contentHash(object), v.hash, `hash: ${v.name}`);
      assert.equal(cronch.hashOf(cronch.objectHeader(object)), v.hash, `hash: ${v.name}`);
    } else {
      assert.equal(rejection(() => cronch.decodeObject(bytes)).kind, "invalid", v.name);
    }
  }
});

test("messages.json", () => {
  for (const v of load("messages.json")) {
    const bytes = unhex(v.hex);
    if (v.valid) {
      const envelope = cronch.decodeEnvelope(bytes);
      assert.equal(hex(cronch.encodeEnvelope(envelope)), v.hex, `re-encoded: ${v.name}`);
      assert.equal(cronch.requestHash(envelope), v.request_hash, `request hash: ${v.name}`);
      assert.equal(cronch.hashOf(bytes), v.request_hash, `request hash: ${v.name}`);
    } else {
      const e = rejection(() => cronch.decodeEnvelope(bytes));
      assert.equal(e.kind, v.error, `error: ${v.name}`);
      if (e.kind === "unsupported_version") {
        assert.equal(typeof e.version, "bigint", v.name);
      }
    }
  }
});
