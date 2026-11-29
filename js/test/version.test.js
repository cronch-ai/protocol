import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";

const read = (relative) => fs.readFileSync(new URL(relative, import.meta.url), "utf8");

test("the package's version is the crate's, which names the release", () => {
  const crate = read("../../rust/cronch-protocol/Cargo.toml").match(/^version = "([^"]+)"/m)[1];
  assert.equal(JSON.parse(read("../package.json")).version, crate);
});
