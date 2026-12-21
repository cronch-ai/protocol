// nanoda, an independent Lean kernel (@cronch/lean, from cronch-ai/lean-wasm), on each export named on
// the command line. Prints one line per export: `accepted`, or `rejected: <reason>`. Used by
// check_release.py. Needs @cronch/lean where Node finds it: NODE_PATH=<dir with @cronch/lean>.

import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";

const require = createRequire(pathToFileURL(`${process.cwd()}/`));
const { instantiate } = await import(pathToFileURL(require.resolve("@cronch/lean")).href);
const wasm = readFileSync(require.resolve("@cronch/lean/lean.wasm"));

for (const path of process.argv.slice(2)) {
  // A fresh instance for each export, so no check sees another's state.
  const checked = await (await instantiate(wasm)).checkExport(readFileSync(path, "utf8"));
  console.log(checked.result === "accepted" ? "accepted" : `rejected: ${checked.reason.replaceAll("\n", " ")}`);
}
