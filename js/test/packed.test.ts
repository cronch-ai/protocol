// The package as a user installs it: `npm pack`, installed into an empty project, which then
// reads the Lean releases from `cronch-protocol/lean4`, imports the reference node from
// `cronch-protocol/node` and fetches an object from one node with another, then runs the
// conformance suite against that node, both from `cronch-protocol/conformance` and as the
// `cronch-conformance` bin, with nothing from this repository on its path.

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";

const js = path.join(import.meta.dirname, "..");
const npm = process.platform === "win32" ? "npm.cmd" : "npm";

const user = `
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { promisify } from "node:util";
import { call, newKey, put, serve } from "cronch-protocol/node";
import { conformance } from "cronch-protocol/conformance";
import { lean4Releases } from "cronch-protocol/lean4";
import type { Key, Node } from "cronch-protocol/node";
import type { CronchObject } from "cronch-protocol";
import { contentHash } from "cronch-protocol";

assert.deepEqual(lean4Releases().map((r) => [r.release, contentHash(r.language)]), [
  ["4.35.0", "bafyreicjssppqoqsq3qiguccessmewa7jnghsxrsahpyoxbtmwmdfwen6y"],
  ["4.37.0-rc1", "bafyreihj7ayt7mesm2tgp5ppsetlujcn35tsup62bprifgee5kvapy7d5e"],
]);

const b: Node = { key: newKey(), objects: new Map(), solve: () => undefined };
const object: CronchObject = {
  type: "construction",
  term: { type: "lean4/source", release: "4.35.0", text: "rfl", links: [] },
};
const hash = put(b, object);
const served = await serve(b);
try {
  const a: Key = newKey();
  assert.deepEqual(await call(a, { url: served.url, key: b.key.public }, { type: "fetch", hash }), object);
  console.log("fetched");
  const found = await conformance({ url: served.url, key: b.key.public });
  assert.deepEqual(found.filter((f) => f.failure !== undefined), []);
  const { stdout } = await promisify(execFile)("node_modules/.bin/cronch-conformance", [served.url, "--key", b.key.public]);
  assert.equal(stdout.split("\\n").filter((l) => l.startsWith("ok ")).length, found.length);
  console.log("conforms");
} finally {
  await served.close();
}
`;

test("the packed package serves its reference node and conformance suite", () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "cronch-packed-"));
  try {
    const [{ filename }] = JSON.parse(
      execFileSync(npm, ["pack", "--json", "--pack-destination", dir], { cwd: js, encoding: "utf8" }),
    );
    fs.writeFileSync(path.join(dir, "package.json"), JSON.stringify({ type: "module", private: true }));
    execFileSync(npm, ["install", "--no-audit", "--no-fund", "--offline", path.join(dir, filename)], {
      cwd: dir,
      stdio: "ignore",
    });
    fs.writeFileSync(path.join(dir, "user.ts"), user);

    // Its types resolve from the installed package alone (the node's @types/node is this
    // package's dev dependency, so it's lent here).
    execFileSync(
      process.execPath,
      [
        path.join(js, "node_modules", "typescript", "bin", "tsc"),
        "--noEmit", "--strict", "--module", "nodenext", "--target", "es2023",
        "--allowImportingTsExtensions", "--types", "node",
        "--typeRoots", path.join(js, "node_modules", "@types"),
        "user.ts",
      ],
      { cwd: dir, stdio: "inherit" },
    );
    assert.equal(
      execFileSync(process.execPath, ["user.ts"], { cwd: dir, encoding: "utf8" }).trim(),
      "fetched\nconforms",
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
