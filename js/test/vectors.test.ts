import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.ts";
import { hex, thrown, unchecked, unhex } from "./cronch.ts";
import type { CronchObject, Hash, Lean4Ref } from "./cronch.ts";
import { lean4Releases } from "cronch-protocol/lean4";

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
  for (const v of file.compositions) {
    const objects = [...v.translations.flatMap((t: string) => pool[t]), ...v.objects.map(decode)];
    const args = [decode(v.construction), decode(v.goal), objects, v.filling] as const;
    const checker = [v.release, v.commit, v.language] as const;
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
      rejection(() => cronch.lean4ExportDefinition(v.definition, objects, v.release, v.commit, v.language));
      continue;
    }
    const composed = cronch.lean4ExportDefinition(v.definition, objects, v.release, v.commit, v.language);
    assert.deepEqual({ ...composed, formed: exportSha256(composed.formed) }, { formed: v.export_sha256, open: v.open }, v.name);
    const axioms = cronch.lean4DefinitionAxioms(v.definition, objects, v.language);
    assert.deepEqual(axioms, { formed: v.axioms, open: v.open }, v.name);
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

test("lean4Releases: lean4.json's releases, each with its language and built-ins' summary", () => {
  const file = vectorFile("lean4.json");
  const releases = lean4Releases();
  assert.deepEqual(releases.map((r) => r.release), Object.keys(file.languages));
  for (const r of releases) {
    // Its language is the one lean4.json names for it.
    assert.equal(cronch.contentHash(r.language), file.languages[r.release], r.release);
    // Its commit is its export of the built-ins', and its summary what lean4.json gives that
    // export's translation.
    const builtins = file.translations.find((t: { with: string | null; language: Hash }) =>
      t.with === null && t.language === file.languages[r.release]);
    const ndjson = fs.readFileSync(path.join(dir, builtins.export), "utf8");
    const { meta } = JSON.parse(ndjson.slice(0, ndjson.indexOf("\n")));
    assert.equal(r.commit, meta.lean.githash, r.release);
    assert.deepEqual(r.summary, builtins.refs, r.release);
  }
  // And the summary does its job: each export lean4.json translates "with" a release's built-ins
  // gives the same language and objects translated with that release's summary instead.
  for (const t of file.translations.filter((t: { with: string | null }) => t.with !== null)) {
    const release = releases.find((r) =>
      cronch.contentHash(r.language) === file.translations.find((b: { export: string }) => b.export === t.with).language);
    assert.ok(release, t.export);
    const made = cronch.lean4Translate(fs.readFileSync(path.join(dir, t.export), "utf8"), release.summary);
    assert.equal(made.language, t.language, t.export);
    assert.deepEqual(made.objects.map((o) => cronch.contentHash(o)).sort(byDigest), t.objects, t.export);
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
