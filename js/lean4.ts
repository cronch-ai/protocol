// The Lean releases whose built-ins this package translates (spec/languages/lean4.md, Section 2):
// each one's commit, its `lean4` language and the summary of its built-ins. build.ts computes them
// from vectors/lean4/builtins*.ndjson, one export per release that vectors/lean4.json's
// `languages` lists, so a node needs neither the exports nor its own copy of what they translate to.

import * as cronch from "cronch-protocol";
import type { CronchObject, Lean4Ref } from "cronch-protocol";
import stored from "./lean4-releases.json" with { type: "json" };

/** A Lean release and what translating its built-ins gives. */
export interface Lean4Release {
  /** The release, as its export's `meta.lean.version` names it, e.g. `4.35.0`. */
  release: string;
  /** The commit it is built from, its export's `meta.lean.githash`. */
  commit: string;
  /** Its language: the `language` object whose table gives each built-in its reference. */
  language: CronchObject;
  /**
   * The reference of each built-in and of every declaration they use: what `lean4Translate` takes
   * as `fixed` to translate an export that doesn't declare the built-ins itself.
   */
  summary: Record<string, Lean4Ref>;
}

/** What build.ts writes for each release: the language as the hex of its encoding. */
interface Stored {
  release: string;
  commit: string;
  language: string;
  summary: Record<string, Lean4Ref>;
}

const unhex = (s: string): Uint8Array => Uint8Array.from(s.match(/../g) ?? [], (b) => parseInt(b, 16));

/** Every release this package translates the built-ins of, oldest first. Needs `initSync` first. */
export function lean4Releases(): Lean4Release[] {
  // The JSON's inferred type spells out every name, and a reference as a plain array.
  return (stored as unknown as Stored[]).map((r) => ({
    release: r.release,
    commit: r.commit,
    language: cronch.decodeObject(unhex(r.language)),
    summary: r.summary,
  }));
}
