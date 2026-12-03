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
  const file = JSON.parse(fs.readFileSync(path.join(dir, "lean4.json"), "utf8"));
  const decode = (o) => cronch.decodeObject(unhex(o));
  for (const v of file.vectors) {
    if (v.definition !== undefined) {
      const definition = decode(v.definition);
      if (v.valid) cronch.lean4CheckDefinition(definition);
      else rejection(() => cronch.lean4CheckDefinition(definition));
      continue;
    }
    const goal = decode(v.goal);
    if (v.construction === undefined) {
      if (v.valid) {
        cronch.lean4CheckGoal(goal);
        assert.equal(cronch.lean4HoleName(cronch.contentHash(goal)), v.hole_name, v.name);
      } else {
        rejection(() => cronch.lean4CheckGoal(goal));
      }
      continue;
    }
    const construction = decode(v.construction);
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
  }
  const pool = {};
  for (const t of file.translations) {
    const ndjson = fs.readFileSync(path.join(dir, t.export), "utf8");
    const made = cronch.lean4Translate(t.spec_lang, ndjson, {});
    const hashes = made.objects.map((o) => cronch.contentHash(o)).sort();
    assert.deepEqual(hashes, t.objects, t.export);
    assert.deepEqual(made.refs, t.refs, t.export);
    assert.deepEqual(made.untranslated, t.untranslated, t.export);
    pool[t.export] = made.objects;
  }
  for (const v of file.compositions) {
    const construction = decode(v.construction);
    const objects = [...v.translations.flatMap((t) => pool[t]), ...v.objects.map(decode)];
    const lean4Module = v.open_holes ? cronch.lean4ModuleWithOpenHoles : cronch.lean4Module;
    const lean4Export = v.open_holes ? cronch.lean4ExportWithOpenHoles : cronch.lean4Export;
    const lean4Axioms = v.open_holes ? cronch.lean4AxiomsWithOpenHoles : cronch.lean4Axioms;
    if (v.release === undefined) {
      if (v.module === null) {
        rejection(() => lean4Module(construction, objects, v.filling));
      } else {
        assert.equal(lean4Module(construction, objects, v.filling), v.module, v.name);
      }
      continue;
    }
    if (v.export === null) {
      rejection(() => lean4Export(construction, objects, v.filling, v.release));
      continue;
    }
    assert.equal(lean4Export(construction, objects, v.filling, v.release), v.export, v.name);
    assert.deepEqual(lean4Axioms(construction, objects, v.filling), v.axioms, v.name);
  }
  for (const v of file.definitions) {
    const objects = [...v.translations.flatMap((t) => pool[t]), ...v.objects.map(decode)];
    if (v.export === null) {
      rejection(() => cronch.lean4ExportDefinition(v.definition, objects, v.release));
      continue;
    }
    assert.equal(cronch.lean4ExportDefinition(v.definition, objects, v.release), v.export, v.name);
    assert.deepEqual(cronch.lean4DefinitionAxioms(v.definition, objects), v.axioms, v.name);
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
    const verusModule = v.open_holes ? cronch.verusModuleWithOpenHoles : cronch.verusModule;
    if (v.module === null) {
      rejection(() => verusModule(construction, objects, v.filling));
    } else {
      assert.equal(verusModule(construction, objects, v.filling), v.module, v.name);
    }
  }
});

test("lean4-identity.json", () => {
  const file = JSON.parse(fs.readFileSync(path.join(dir, "lean4-identity.json"), "utf8"));
  for (const v of file.vectors) {
    const got = cronch.lean4Identity(cronch.decodeObject(unhex(v.goal)));
    assert.equal(hex(got.identityKey), v.identity_key, v.name);
    assert.equal(got.identity, v.identity, v.name);
  }
  for (const v of file.sources) {
    const ndjson = fs.readFileSync(path.join(dir, v.export), "utf8");
    const got = cronch.lean4IdentityOfType("lean4@1", ndjson, "sha256_identity", v.fixed);
    assert.equal(hex(got.identityKey), v.identity_key, v.name);
    assert.equal(got.identity, v.identity, v.name);
    assert.throws(() => cronch.lean4IdentityOfType("lean4@1", ndjson, "other", v.fixed), v.name);
  }
});
