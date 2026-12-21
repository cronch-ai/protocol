import assert from "node:assert/strict";
import fs from "node:fs";
import { initSync } from "cronch-protocol";

initSync({ module: fs.readFileSync(new URL(import.meta.resolve("cronch-protocol/cronch_protocol.wasm"))) });

export * from "cronch-protocol";

/**
 * `value`, typed as anything: for a test that passes a structure of the wrong shape on purpose,
 * or reads a field the declared type doesn't name.
 */
export const unchecked = (value: unknown): any => value;

export const hex = (bytes: Uint8Array): string => Buffer.from(bytes).toString("hex");
export const unhex = (s: string): Uint8Array => new Uint8Array(Buffer.from(s, "hex"));

/** What `f` throws, as an error with a `name` and the `CronchError` fields. */
export function thrown(f: () => unknown): Error & { kind?: string; version?: bigint } {
  try {
    f();
  } catch (e) {
    assert.ok(e instanceof Error, `not an Error: ${e}`);
    return e;
  }
  assert.fail("nothing thrown");
}

/** A test vector: JSON from `vectors/`, its other fields as the file's description defines them. */
export interface Vector {
  name: string;
  hex: string;
  valid?: boolean;
  [field: string]: any;
}

/** The vectors of `vectors/<file>`. */
export function vectors(file: string): Vector[] {
  const url = new URL(`../../vectors/${file}`, import.meta.url);
  return JSON.parse(fs.readFileSync(url, "utf8")).vectors;
}
