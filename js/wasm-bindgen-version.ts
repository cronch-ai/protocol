// The wasm-bindgen release the package is built with: the one rust/Cargo.lock pins, which the
// wasm-bindgen CLI must match. Run directly, it prints it.

import fs from "node:fs";
import { fileURLToPath } from "node:url";

const lock = fs.readFileSync(new URL("../rust/Cargo.lock", import.meta.url), "utf8");
const found = lock.match(/name = "wasm-bindgen"\nversion = "([^"]+)"/);
if (!found) throw new Error("rust/Cargo.lock doesn't pin wasm-bindgen");

export const wasmBindgenVersion: string = found[1];

if (process.argv[1] === fileURLToPath(import.meta.url)) console.log(wasmBindgenVersion);
