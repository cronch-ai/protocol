import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.ts";
import { hex, thrown, unchecked, unhex } from "./cronch.ts";
import type { CronchObject, Hash, Lean4Action, Lean4Ref, Lean4Use } from "./cronch.ts";

const dir = path.join(import.meta.dirname, "..", "..", "vectors");
// A hash's text form is base32, whose alphabet does not sort as the digest does.
const byDigest = (x: Hash, y: Hash) => Buffer.compare(cronch.parseHash(x), cronch.parseHash(y));
const load = cronch.vectors;
/** The hex SHA-256 of an export's bytes, as `lean4.json` gives it. */
const exportSha256 = (exported: string) => createHash("sha256").update(exported).digest("hex");

/** A file of `vectors/` with more than a `vectors` list, its fields as its description defines them. */
function vectorFile(name: string) {
  return unchecked(JSON.parse(fs.readFileSync(path.join(dir, name), "utf8")));
}

function rejection(f: () => unknown) {
  const e = thrown(f);
  assert.equal(e.name, "CronchError", `not a CronchError: ${e}`);
  return e;
}

test("cbor.json", () => {
  for (const v of load("cbor.json").filter((v) => !v.valid)) {
    assert.equal(rejection(() => cronch.decodeObject(unhex(v.hex))).kind, "invalid", v.name);
  }
});

test("signed-v1-check-receipts.json: a check run is read as a check receipt", () => {
  for (const v of load("signed-v1-check-receipts.json")) {
    const object = cronch.decodeObject(unhex(v.hex));
    if (v.valid) {
      assert.equal(cronch.verifyCheckReceipt(object), v.key, `key: ${v.name}`);
      assert.equal(cronch.contentHash(object), v.hash, `hash: ${v.name}`);
    } else {
      rejection(() => cronch.verifyCheckReceipt(object));
    }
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
      const result = envelope.payload.type === "response" ? envelope.payload.result : undefined;
      if (result?.type === "failure" && result.reason === "missing") {
        if (v.discard) rejection(() => cronch.lacks(result));
        else assert.deepEqual(cronch.lacks(result), v.missing, `missing: ${v.name}`);
      }
    } else {
      const e = rejection(() => cronch.decodeEnvelope(bytes));
      assert.equal(e.kind, v.error, `error: ${v.name}`);
      if (e.kind === "unsupported_version") {
        assert.equal(typeof e.version, "bigint", v.name);
      }
    }
  }
});

test("http.json", () => {
  const set = (items: unknown[]) => [...items].map(String).sort();
  for (const v of vectorFile("http.json").vectors) {
    const bytes = unhex(v.hex);
    if (!v.valid) {
      assert.equal(rejection(() => cronch.decodeDescriptor(bytes)).kind, "invalid", v.name);
      continue;
    }
    const d = cronch.decodeDescriptor(bytes);
    assert.equal(hex(cronch.encodeDescriptor(d)), v.hex, `re-encoded: ${v.name}`);
    assert.equal(d.endpoint, v.endpoint, v.name);
    assert.equal(d.max_message_bytes, BigInt(v.max_message_bytes), v.name);
    for (const k of ["versions", "extensions", "languages", "keys"] as const) {
      assert.deepEqual(set(d[k]), set(v[k]), `${k}: ${v.name}`);
    }
    assert.deepEqual(set(d.logs ?? []), set(v.logs), `logs: ${v.name}`);
  }
});

test("lean4.json", () => {
  const file = vectorFile("lean4.json");
  const decode = (o: string) => cronch.decodeObject(unhex(o));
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
  }
  const pool: Record<string, CronchObject[]> = {};
  const refs: Record<string, Record<string, Lean4Ref>> = {};
  // The built-ins first: the others are translated with their references.
  const ordered = [...file.translations.filter((t: { with: string | null }) => t.with === null), ...file.translations.filter((t: { with: string | null }) => t.with !== null)];
  for (const t of ordered) {
    const ndjson = fs.readFileSync(path.join(dir, t.export), "utf8");
    const made = cronch.lean4Translate(ndjson, t.with === null ? {} : refs[t.with]);
    assert.equal(made.language, t.language, t.export);
    refs[t.export] = made.refs;
    const hashes = made.objects.map((o) => cronch.contentHash(o)).sort(byDigest);
    assert.deepEqual(hashes, t.objects, t.export);
    assert.deepEqual(made.refs, t.refs, t.export);
    assert.deepEqual(made.untranslated, t.untranslated, t.export);
    pool[t.export] = made.objects;
  }
  for (const e of file.exports) {
    // What a number holds in a field that no release has is for the other implementations' tests.
    if (e.fields !== undefined) continue;
    const translate = () => cronch.lean4Translate(e.export, refs[e.with]);
    if (e.refused) rejection(translate);
    else {
      const made = translate();
      if (e.refs !== undefined) assert.deepEqual([made.refs, made.untranslated], [e.refs, e.untranslated], e.name);
    }
  }
  for (const v of file.compositions) {
    const objects = [...v.translations.flatMap((t: string) => pool[t]), ...v.objects.map(decode)];
    const args = [decode(v.construction), decode(v.goal), objects, v.filling] as const;
    const checker = [v.release, v.commit, v.language, v.format] as const;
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
    if (v.export_sha256 === null) {
      rejection(() => cronch.lean4ExportWithOpenGoals(...args, ...checker));
      rejection(() => cronch.lean4Export(...args, ...checker));
      continue;
    }
    const composed = cronch.lean4ExportWithOpenGoals(...args, ...checker);
    assert.deepEqual({ ...composed, formed: exportSha256(composed.formed) }, { formed: v.export_sha256, open: v.open }, v.name);
    assert.deepEqual(cronch.lean4AxiomsWithOpenGoals(...args, v.language), v.axioms, v.name);
    if (v.open.length === 0) {
      assert.equal(exportSha256(cronch.lean4Export(...args, ...checker)), v.export_sha256, v.name);
      assert.deepEqual(cronch.lean4Axioms(...args, v.language), v.axioms, v.name);
    } else {
      rejection(() => cronch.lean4Export(...args, ...checker));
      rejection(() => cronch.lean4Axioms(...args, v.language));
    }
  }
  for (const v of file.definitions) {
    const objects = [...v.translations.flatMap((t: string) => pool[t]), ...v.objects.map(decode)];
    if (v.export_sha256 === null) {
      rejection(() => cronch.lean4ExportDefinition(v.definition, objects, v.release, v.commit, v.language, v.format));
      continue;
    }
    const composed = cronch.lean4ExportDefinition(v.definition, objects, v.release, v.commit, v.language, v.format);
    assert.deepEqual({ ...composed, formed: exportSha256(composed.formed) }, { formed: v.export_sha256, open: v.open }, v.name);
    const axioms = cronch.lean4DefinitionAxioms(v.definition, objects, v.language);
    assert.deepEqual(axioms, { formed: v.axioms, open: v.open }, v.name);
  }
});

test("lean4.json programs: uses, program goals, machines, step goals and splits", () => {
  const file = vectorFile("lean4.json");
  const { languages, programs } = file;
  const library = { language: languages["4.35.0"], refs: programs.library };
  const decode = (h: string) => cronch.decodeObject(unhex(h));
  for (const v of programs.goals) {
    const goal = decode(v.goal);
    assert.equal(cronch.contentHash(goal), v.goal_hash, v.name);
    if (v.uses === null) rejection(() => cronch.lean4ProgramUses(goal, library));
    else assert.deepEqual(cronch.lean4ProgramUses(goal, library), v.uses, v.name);
  }
  const data = (h: string) => cronch.decodeCbor(unhex(h));
  for (const v of programs.steps) {
    const machine = unchecked(decode(v.machine)).term;
    const action: Lean4Action = "halt" in v.action
      ? { halt: data(v.action.halt) }
      : { request: [v.action.request[0], v.action.request[1], data(v.action.request[2])] };
    const goal = cronch.lean4StepGoal(machine, data(v.input), v.responses.map(data), action, library);
    assert.equal(hex(cronch.encodeObject(goal)), v.goal, v.name);
    const composition = file.compositions.find((c: { name: string }) => c.name === v.name);
    assert.equal(hex(cronch.encodeObject(cronch.lean4StepConstruction(action, library))), composition.construction, v.name);
    // The uses that a program goal is formed from are the uses read back from it.
    const http = "bafyreiav5smc3oioriryid4p4sj5u3vhmtlvgwjddv47z4h2npgn4haj44";
    for (const uses of [[], [[http, ["get", "post"]]]] as Lean4Use[][]) {
      const formed = cronch.lean4ProgramGoal(uses, machine, library);
      assert.deepEqual(cronch.lean4ProgramUses(formed, library), uses, v.name);
    }
  }
  rejection(() => cronch.lean4ProgramUses(decode(programs.steps[0].goal), library));
  for (const v of programs.machines) {
    const program = decode(v.program);
    if (v.machine === null) rejection(() => cronch.lean4ProgramMachine(program, library));
    else assert.deepEqual(cronch.lean4ProgramMachine(program, library), unchecked(decode(v.machine)).term, v.name);
  }
  for (const v of programs.splits) {
    const goal = decode(v.goal);
    const machine = unchecked(decode(v.machine)).term;
    if (v.obligation === null) {
      rejection(() => cronch.lean4ProgramObligation(goal, machine, library));
      rejection(() => cronch.lean4ProgramSketch(goal, machine, library));
      continue;
    }
    const obligation = cronch.lean4ProgramObligation(goal, machine, library);
    const sketch = cronch.lean4ProgramSketch(goal, machine, library);
    assert.equal(hex(cronch.encodeObject(obligation)), v.obligation, v.name);
    assert.equal(cronch.contentHash(obligation), v.obligation_hash, v.name);
    assert.equal(hex(cronch.encodeObject(sketch)), v.sketch, v.name);
    assert.equal(cronch.contentHash(sketch), v.sketch_hash, v.name);
  }
});

test("rocq.json", () => {
  const file = vectorFile("rocq.json");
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
        const objects = v.objects.map((o: string) => cronch.decodeObject(unhex(o)));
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
    const objects = v.objects.map((o: string) => cronch.decodeObject(unhex(o)));
    const args = [construction, goal, objects, v.filling] as const;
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
  const file = vectorFile("verus.json");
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
      if (v.module !== undefined) {
        const objects = v.objects.map((o: string) => cronch.decodeObject(unhex(o)));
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
    const objects = v.objects.map((o: string) => cronch.decodeObject(unhex(o)));
    const args = [construction, goal, objects, v.filling] as const;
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
  const file = vectorFile("dafny.json");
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
      if (v.module !== undefined) {
        const objects = v.objects.map((o: string) => cronch.decodeObject(unhex(o)));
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
    const objects = v.objects.map((o: string) => cronch.decodeObject(unhex(o)));
    const args = [construction, goal, objects, v.filling] as const;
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

test("lean4BuiltinNames: the names of every built-in table, which a release's export declares", () => {
  assert.equal(cronch.lean4BuiltinNames().length, 57);
  assert.deepEqual(cronch.lean4BuiltinNames("3.1.0"), cronch.lean4BuiltinNames());
  assert.deepEqual(cronch.lean4BuiltinNames("4.0.0"), []);
  const file = vectorFile("lean4.json");
  for (const t of file.translations.filter((t: { with: string | null }) => t.with === null)) {
    // The names of its language's table, in order.
    const ndjson = fs.readFileSync(path.join(dir, t.export), "utf8");
    const names = cronch.lean4BuiltinNames(JSON.parse(ndjson.slice(0, ndjson.indexOf("\n"))).meta.format.version);
    const made = cronch.lean4Translate(ndjson, {});
    const language = unchecked(made.objects.find((o) => cronch.contentHash(o) === made.language));
    assert.deepEqual(language.prelude.table.map((b: [string]) => b[0]), names, t.export);
  }
});

test("lean4-identity.json", () => {
  const file = vectorFile("lean4-identity.json");
  // The goals are in the language of 4.35.0's built-ins.
  const builtins = cronch.lean4Translate(fs.readFileSync(path.join(dir, "lean4/builtins.ndjson"), "utf8"), {});
  const language = builtins.objects.find((o) => cronch.contentHash(o) === builtins.language);
  assert.ok(language);
  for (const v of file.vectors) {
    const got = cronch.lean4Identity(cronch.decodeObject(unhex(v.goal)), language);
    assert.equal(hex(got.identityKey), v.identity_key, v.name);
    assert.equal(got.identity, v.identity, v.name);
  }
  for (const v of file.sources) {
    const ndjson = fs.readFileSync(path.join(dir, v.export), "utf8");
    const fixed = { ...builtins.refs, ...v.fixed };
    const got = cronch.lean4IdentityOfType(ndjson, "sha256_identity", fixed);
    assert.equal(hex(got.identityKey), v.identity_key, v.name);
    assert.equal(got.identity, v.identity, v.name);
    assert.throws(() => cronch.lean4IdentityOfType(ndjson, "other", fixed), v.name);
  }
});
