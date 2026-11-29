import fs from "node:fs";
import { initSync } from "cronch-protocol";

initSync({ module: fs.readFileSync(new URL(import.meta.resolve("cronch-protocol/cronch_protocol.wasm"))) });

export * from "cronch-protocol";
