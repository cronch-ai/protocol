import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";
import { contentHash, decodeObject, hex, migrate, unhex, version } from "./cronch.ts";
import type { Vector } from "./cronch.ts";

const dir = new URL("../../migrations/", import.meta.url);
const steps = fs
  .readdirSync(dir)
  .filter((f) => f.endsWith(".json"))
  .map((f) => {
    const [from, to] = f.slice(0, -".json".length).split("-");
    const step: { hand_written?: unknown[] } = JSON.parse(fs.readFileSync(new URL(f, dir), "utf8"));
    return { from, to, ...step };
  });
const bytes = unhex("a10102");
const key = (release: string) => release.split(".").map((n) => n.padStart(6, "0")).join(".");
const mappings = (vector: Vector) => ({
  objects: vector.objects ?? {},
  languages: Object.fromEntries(
    Object.entries<string>(vector.languages ?? {}).map(([from, bytes]) => [
      from,
      decodeObject(unhex(bytes)),
    ]),
  ),
});

test("an object at this release migrates to itself", () => {
  assert.equal(hex(migrate(version(), bytes)), hex(bytes));
});

test("each step's hand-written vectors are what migrate makes, or migrate refuses the step", () => {
  for (const step of steps.filter((s) => s.hand_written?.length)) {
    const vectors = new URL(`${step.from}-${step.to}/`, dir);
    if (!fs.existsSync(vectors)) {
      assert.throws(() => migrate(step.from, bytes), new RegExp(`to ${step.to}`), step.to);
      continue;
    }
    for (const f of fs.readdirSync(vectors)) {
      const file: { vectors: Vector[] } = JSON.parse(fs.readFileSync(new URL(f, vectors), "utf8"));
      for (const v of file.vectors) {
        if (v.throws) {
          assert.throws(
            () => migrate(step.from, unhex(v.old), mappings(v)),
            new RegExp(v.throws),
            `${step.to} ${f} ${v.name}`,
          );
        } else {
          // `new` is the object at `step.to`; later steps carry both on to this release alike.
          const migrated = migrate(step.from, unhex(v.old), mappings(v));
          const expected = migrate(step.to, unhex(v.new), mappings(v));
          assert.equal(hex(migrated), hex(expected), `${step.to} ${f} ${v.name}`);
          if (v.hash) {
            assert.equal(contentHash(decodeObject(unhex(v.new))), v.hash, `${step.to} ${f} ${v.name}`);
          }
        }
      }
    }
  }
});

test("after the last hand-written step, every release's bytes are this release's", () => {
  const last = steps
    .filter((s) => s.hand_written?.length)
    .map((s) => s.to)
    .sort((a, b) => (key(a) < key(b) ? -1 : 1))
    .at(-1)!;
  const after = [last, ...steps.map((s) => s.from).filter((r) => key(r) > key(last))];
  for (const release of after) {
    assert.equal(hex(migrate(release, bytes)), hex(bytes), release);
  }
});

test("migrate refuses what isn't a release", () => {
  assert.throws(() => migrate("v0.16", bytes), TypeError);
});
