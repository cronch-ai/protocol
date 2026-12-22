#!/usr/bin/env node
// cronch-conformance <url> --key <node key>: runs the conformance suite against the node at <url>,
// prints one line per check, and exits 1 if any fails. A check of an extension
// the node's descriptor doesn't list is skipped.

import { conformance } from "./conformance.ts";

const args = process.argv.slice(2);
const at = args.indexOf("--key");
const key = at >= 0 ? args[at + 1] : undefined;
const url = args.find((a, i) => !a.startsWith("--") && i !== at + 1);
if (!url || !key) {
  console.error("usage: cronch-conformance <url> --key <node key>");
  process.exit(2);
}

const found = await conformance({ url, key });
for (const { check, failure, skipped } of found) {
  if (failure !== undefined) console.log(`FAIL  ${check}: ${failure}`);
  else if (skipped !== undefined) console.log(`skip  ${check}: ${skipped}`);
  else console.log(`ok    ${check}`);
}
process.exit(found.some((f) => f.failure !== undefined) ? 1 : 0);
