import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";
import { version } from "./cronch.ts";

const read = (relative: string) => fs.readFileSync(new URL(relative, import.meta.url), "utf8");
const workspace = read("../../rust/Cargo.toml").match(/^version = "([^"]+)"/m)![1];

test("the package's version is the workspace's, which names the release", () => {
  assert.equal(JSON.parse(read("../package.json")).version, workspace);
});

test("version() names the same release", () => {
  assert.equal(version(), workspace);
});
