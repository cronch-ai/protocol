import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.js";

const dir = path.join(import.meta.dirname, "..", "..", "vectors");
const hex = (bytes) => Buffer.from(bytes).toString("hex");
const unhex = (s) => new Uint8Array(Buffer.from(s, "hex"));

function load(name) {
  return JSON.parse(fs.readFileSync(path.join(dir, name), "utf8")).vectors;
}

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

test("cbor.json", () => {
  for (const v of load("cbor.json").filter((v) => !v.valid)) {
    assert.equal(rejection(() => cronch.decodeObject(unhex(v.hex))).kind, "invalid", v.name);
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

test("lean4.json", () => {
  for (const v of load("lean4.json")) {
    const goal = cronch.decodeObject(unhex(v.goal));
    if (v.construction === undefined) {
      if (v.valid) {
        cronch.lean4CheckGoal(goal);
        assert.equal(cronch.lean4HoleName(cronch.contentHash(goal)), v.hole_name, v.name);
      } else {
        rejection(() => cronch.lean4CheckGoal(goal));
      }
      continue;
    }
    const construction = cronch.decodeObject(unhex(v.construction));
    if (!v.valid) {
      rejection(() => cronch.lean4CheckConstruction(construction, goal));
      continue;
    }
    cronch.lean4CheckConstruction(construction, goal);
    assert.equal(
      cronch.lean4CitationName(cronch.contentHash(construction)),
      v.citation_name,
      v.name,
    );
    const objects = [goal, ...v.objects.map((o) => cronch.decodeObject(unhex(o)))];
    if (v.module === null) {
      rejection(() => cronch.lean4Module(construction, objects, v.filling));
    } else {
      assert.equal(cronch.lean4Module(construction, objects, v.filling), v.module, v.name);
    }
  }
});

test("verus.json", () => {
  for (const v of load("verus.json")) {
    if (v.definition !== undefined) {
      const definition = cronch.decodeObject(unhex(v.definition));
      if (v.valid) {
        cronch.verusCheckDefinition(definition);
        assert.equal(
          cronch.verusCitationName(cronch.contentHash(definition)),
          v.citation_name,
          v.name,
        );
        if (v.module !== undefined) {
          const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
          if (v.module === null) {
            rejection(() => cronch.verusDefinitionModule(definition, objects));
          } else {
            assert.equal(cronch.verusDefinitionModule(definition, objects), v.module, v.name);
          }
        }
      } else {
        rejection(() => cronch.verusCheckDefinition(definition));
      }
      continue;
    }
    const goal = cronch.decodeObject(unhex(v.goal));
    if (v.construction === undefined) {
      if (v.valid) {
        cronch.verusCheckGoal(goal);
        assert.equal(cronch.verusHoleName(cronch.contentHash(goal)), v.hole_name, v.name);
      } else {
        rejection(() => cronch.verusCheckGoal(goal));
      }
      continue;
    }
    const construction = cronch.decodeObject(unhex(v.construction));
    if (!v.valid) {
      rejection(() => cronch.verusCheckConstruction(construction, goal));
      continue;
    }
    cronch.verusCheckConstruction(construction, goal);
    assert.equal(
      cronch.verusCitationName(cronch.contentHash(construction)),
      v.citation_name,
      v.name,
    );
    const objects = [goal, ...v.objects.map((o) => cronch.decodeObject(unhex(o)))];
    if (v.module === null) {
      rejection(() => cronch.verusModule(construction, objects, v.filling));
    } else {
      assert.equal(cronch.verusModule(construction, objects, v.filling), v.module, v.name);
    }
  }
});

test("lean4-identity.json", () => {
  for (const v of load("lean4-identity.json")) {
    // The export, as lean4export writes it, with the declaration whose type it is.
    const name = { in: 1000000, str: { pre: 0, str: "sha256_identity" } };
    const decl = { thm: { name: 1000000, levelParams: v.level_params, type: v.type, value: v.type } };
    const ndjson = [...v.export, name, decl].map((l) => JSON.stringify(l)).join("\n");
    const got = cronch.lean4Identity(v.spec_lang, ndjson, "sha256_identity");
    assert.equal(hex(got.identityKey), v.identity_key, v.name);
    assert.equal(got.identity, v.identity, v.name);
    assert.throws(() => cronch.lean4Identity(v.spec_lang, ndjson, "other"), TypeError, v.name);
  }
});
