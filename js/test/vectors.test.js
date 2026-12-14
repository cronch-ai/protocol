import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.js";

const dir = path.join(import.meta.dirname, "..", "..", "vectors");
const hex = (bytes) => Buffer.from(bytes).toString("hex");
const unhex = (s) => new Uint8Array(Buffer.from(s, "hex"));
// A hash's text form is base32, whose alphabet does not sort as the digest does.
const byDigest = (x, y) => Buffer.compare(cronch.parseHash(x), cronch.parseHash(y));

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
      assert.equal(cronch.contentHash(object), v.hash, `hash: ${v.name}`);
      assert.equal(cronch.hashOf(bytes), v.hash, `hash: ${v.name}`);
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
        if (v.goal_name !== undefined) {
          assert.equal(cronch.lean4GoalName(cronch.contentHash(goal)), v.goal_name, v.name);
        }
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
    if (v.def_name !== undefined) {
      assert.equal(cronch.lean4DefName(cronch.contentHash(construction)), v.def_name, v.name);
    }
  }
  const pool = {};
  for (const t of file.translations) {
    const ndjson = fs.readFileSync(path.join(dir, t.export), "utf8");
    const made = cronch.lean4Translate(t.language, ndjson, {});
    const hashes = made.objects.map((o) => cronch.contentHash(o)).sort(byDigest);
    assert.deepEqual(hashes, t.objects, t.export);
    assert.deepEqual(made.refs, t.refs, t.export);
    assert.deepEqual(made.untranslated, t.untranslated, t.export);
    pool[t.export] = made.objects;
  }
  for (const v of file.compositions) {
    const objects = [...v.translations.flatMap((t) => pool[t]), ...v.objects.map(decode)];
    const args = [decode(v.construction), decode(v.goal), objects, v.filling];
    if (v.release === undefined) {
      if (v.module === null) {
        rejection(() => cronch.lean4ModuleWithOpenGoals(...args));
        rejection(() => cronch.lean4Module(...args));
        continue;
      }
      const composed = cronch.lean4ModuleWithOpenGoals(...args);
      assert.deepEqual(composed, { formed: v.module, open: v.open }, v.name);
      if (v.open.length === 0) {
        assert.equal(cronch.lean4Module(...args), v.module, v.name);
      } else {
        rejection(() => cronch.lean4Module(...args));
      }
      continue;
    }
    if (v.export === null) {
      rejection(() => cronch.lean4ExportWithOpenGoals(...args, v.release));
      rejection(() => cronch.lean4Export(...args, v.release));
      continue;
    }
    const composed = cronch.lean4ExportWithOpenGoals(...args, v.release);
    assert.deepEqual(composed, { formed: v.export, open: v.open }, v.name);
    assert.deepEqual(cronch.lean4AxiomsWithOpenGoals(...args), v.axioms, v.name);
    if (v.open.length === 0) {
      assert.equal(cronch.lean4Export(...args, v.release), v.export, v.name);
      assert.deepEqual(cronch.lean4Axioms(...args), v.axioms, v.name);
    } else {
      rejection(() => cronch.lean4Export(...args, v.release));
      rejection(() => cronch.lean4Axioms(...args));
    }
  }
  for (const v of file.definitions) {
    const objects = [...v.translations.flatMap((t) => pool[t]), ...v.objects.map(decode)];
    if (v.export === null) {
      rejection(() => cronch.lean4ExportDefinition(v.definition, objects, v.release));
      continue;
    }
    const composed = cronch.lean4ExportDefinition(v.definition, objects, v.release);
    assert.deepEqual(composed, { formed: v.export, open: v.open }, v.name);
    const axioms = cronch.lean4DefinitionAxioms(v.definition, objects);
    assert.deepEqual(axioms, { formed: v.axioms, open: v.open }, v.name);
  }
});

test("rocq.json", () => {
  const file = JSON.parse(fs.readFileSync(path.join(dir, "rocq.json"), "utf8"));
  assert.equal(cronch.rocqLanguageHash(), file.language_hash);
  assert.equal(cronch.contentHash(cronch.decodeObject(unhex(file.language))), file.language_hash);
  for (const v of file.vectors) {
    if (v.definition !== undefined) {
      const definition = cronch.decodeObject(unhex(v.definition));
      if (!v.valid) {
        rejection(() => cronch.rocqCheckDefinition(definition));
        continue;
      }
      cronch.rocqCheckDefinition(definition);
      if (v.files !== undefined) {
        const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
        if (v.files === null) {
          rejection(() => cronch.rocqDefinitionFiles(definition, objects));
        } else {
          assert.deepEqual(cronch.rocqDefinitionFiles(definition, objects), v.files, v.name);
        }
      }
      continue;
    }
    const goal = cronch.decodeObject(unhex(v.goal));
    if (v.construction === undefined) {
      if (v.valid) {
        cronch.rocqCheckGoal(goal);
        if (v.goal_name !== undefined) {
          assert.equal(cronch.rocqHoleName(cronch.contentHash(goal)), v.hole_name, v.name);
          assert.equal(cronch.rocqGoalName(cronch.contentHash(goal)), v.goal_name, v.name);
        }
      } else {
        rejection(() => cronch.rocqCheckGoal(goal));
      }
      continue;
    }
    const construction = cronch.decodeObject(unhex(v.construction));
    if (!v.valid) {
      rejection(() => cronch.rocqCheckConstruction(construction));
      continue;
    }
    cronch.rocqCheckConstruction(construction);
    if (v.def_name === undefined) continue;
    assert.equal(cronch.rocqDefName(cronch.contentHash(construction)), v.def_name, v.name);
    const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
    const args = [construction, goal, objects, v.filling];
    if (v.files === null) {
      rejection(() => cronch.rocqFilesWithOpenGoals(...args));
      rejection(() => cronch.rocqFiles(...args));
    } else {
      const composed = cronch.rocqFilesWithOpenGoals(...args);
      assert.deepEqual(composed, { formed: v.files, open: v.open }, v.name);
      if (v.open.length === 0) {
        assert.deepEqual(cronch.rocqFiles(...args), v.files, v.name);
      } else {
        rejection(() => cronch.rocqFiles(...args));
      }
    }
  }
});

test("verus.json", () => {
  const file = JSON.parse(fs.readFileSync(path.join(dir, "verus.json"), "utf8"));
  assert.equal(cronch.verusLanguageHash(), file.language_hash);
  assert.equal(cronch.contentHash(cronch.decodeObject(unhex(file.language))), file.language_hash);
  for (const v of file.vectors) {
    if (v.definition !== undefined) {
      const definition = cronch.decodeObject(unhex(v.definition));
      if (!v.valid) {
        rejection(() => cronch.verusCheckDefinition(definition));
        continue;
      }
      cronch.verusCheckDefinition(definition);
      if (v.def_name !== undefined) {
        assert.equal(cronch.verusDefName(cronch.contentHash(definition)), v.def_name, v.name);
      }
      if (v.module !== undefined) {
        const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
        if (v.module === null) {
          rejection(() => cronch.verusDefinitionModule(definition, objects));
        } else {
          assert.equal(cronch.verusDefinitionModule(definition, objects), v.module, v.name);
        }
      }
      continue;
    }
    const goal = cronch.decodeObject(unhex(v.goal));
    if (v.construction === undefined) {
      if (v.valid) {
        cronch.verusCheckGoal(goal);
        if (v.goal_name !== undefined) {
          assert.equal(cronch.verusGoalName(cronch.contentHash(goal)), v.goal_name, v.name);
        }
      } else {
        rejection(() => cronch.verusCheckGoal(goal));
      }
      continue;
    }
    const construction = cronch.decodeObject(unhex(v.construction));
    if (!v.valid) {
      rejection(() => cronch.verusCheckConstruction(construction));
      continue;
    }
    cronch.verusCheckConstruction(construction);
    if (v.def_name === undefined) continue;
    assert.equal(cronch.verusDefName(cronch.contentHash(construction)), v.def_name, v.name);
    const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
    const args = [construction, goal, objects, v.filling];
    if (v.module === null) {
      rejection(() => cronch.verusModuleWithOpenGoals(...args));
      rejection(() => cronch.verusModule(...args));
    } else {
      const composed = cronch.verusModuleWithOpenGoals(...args);
      assert.deepEqual(composed, { formed: v.module, open: v.open }, v.name);
      if (v.open.length === 0) {
        assert.equal(cronch.verusModule(...args), v.module, v.name);
      } else {
        rejection(() => cronch.verusModule(...args));
      }
    }
  }
});

test("dafny.json", () => {
  const file = JSON.parse(fs.readFileSync(path.join(dir, "dafny.json"), "utf8"));
  assert.equal(cronch.dafnyLanguageHash(), file.language_hash);
  assert.equal(cronch.contentHash(cronch.decodeObject(unhex(file.language))), file.language_hash);
  for (const v of file.vectors) {
    if (v.definition !== undefined) {
      const definition = cronch.decodeObject(unhex(v.definition));
      if (!v.valid) {
        rejection(() => cronch.dafnyCheckDefinition(definition));
        continue;
      }
      cronch.dafnyCheckDefinition(definition);
      if (v.def_name !== undefined) {
        assert.equal(cronch.dafnyDefName(cronch.contentHash(definition)), v.def_name, v.name);
      }
      if (v.module !== undefined) {
        const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
        if (v.module === null) {
          rejection(() => cronch.dafnyDefinitionModule(definition, objects));
        } else {
          assert.equal(cronch.dafnyDefinitionModule(definition, objects), v.module, v.name);
        }
      }
      continue;
    }
    const goal = cronch.decodeObject(unhex(v.goal));
    if (v.construction === undefined) {
      if (v.valid) {
        cronch.dafnyCheckGoal(goal);
        if (v.goal_name !== undefined) {
          assert.equal(cronch.dafnyGoalName(cronch.contentHash(goal)), v.goal_name, v.name);
        }
      } else {
        rejection(() => cronch.dafnyCheckGoal(goal));
      }
      continue;
    }
    const construction = cronch.decodeObject(unhex(v.construction));
    if (!v.valid) {
      rejection(() => cronch.dafnyCheckConstruction(construction));
      continue;
    }
    cronch.dafnyCheckConstruction(construction);
    if (v.def_name === undefined) continue;
    assert.equal(cronch.dafnyDefName(cronch.contentHash(construction)), v.def_name, v.name);
    const objects = v.objects.map((o) => cronch.decodeObject(unhex(o)));
    const args = [construction, goal, objects, v.filling];
    if (v.module === null) {
      rejection(() => cronch.dafnyModuleWithOpenGoals(...args));
      rejection(() => cronch.dafnyModule(...args));
    } else {
      const composed = cronch.dafnyModuleWithOpenGoals(...args);
      assert.deepEqual(composed, { formed: v.module, open: v.open }, v.name);
      if (v.open.length === 0) {
        assert.equal(cronch.dafnyModule(...args), v.module, v.name);
      } else {
        rejection(() => cronch.dafnyModule(...args));
      }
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
    const lean = cronch.lean4LanguageHash(1);
    const got = cronch.lean4IdentityOfType(lean, ndjson, "sha256_identity", v.fixed);
    assert.equal(hex(got.identityKey), v.identity_key, v.name);
    assert.equal(got.identity, v.identity, v.name);
    assert.throws(() => cronch.lean4IdentityOfType(lean, ndjson, "other", v.fixed), v.name);
  }
});
