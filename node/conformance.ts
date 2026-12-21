// The conformance suite: a requester that sends a node real messages over HTTP and holds its
// answers to the core (spec/core.md) and the HTTP transport (spec/transports/http.md), with
// `signed/v1`. It needs nothing from the node but its URL and key.
//
// As a requester, it requires every response to be signed by the node's key (signed-v1.md,
// Section 8, lets a requester require that).

import fs from "node:fs";
import { randomBytes } from "node:crypto";
import * as cronch from "cronch-protocol";
import type { Call, CronchObject, Envelope, Outcome } from "cronch-protocol";
import { call, newKey, send } from "./node.ts";
import type { Goal, Key, Peer } from "./node.ts";

/** A namespace no node implements: the suite's probe for `unsupported`. */
export const probe = "conformance-probe/v1";

/** A goal no node has seen: its spec holds 16 random bytes. */
function freshGoal(): Goal {
  const text = `conformance ${randomBytes(16).toString("hex")}`;
  return {
    type: "goal",
    language: cronch.contentHash(cronch.combinatorsLanguage()),
    spec: { type: "example/text", text },
  };
}

const envelope = (
  payload: Envelope["payload"],
  ext: Envelope["ext"] = {},
  required: string[] = [],
): Envelope => ({
  type: "envelope",
  nonce: randomBytes(16),
  payload,
  ext,
  required,
});

const resultOf = (response: Envelope) => (response.payload as { result: Outcome }).result;

/** `bytes` POSTed to `url` with `contentType`, and the status of the answer. */
async function post(url: string, bytes: Uint8Array, contentType = "application/cbor"): Promise<number> {
  const answered = await fetch(url, {
    method: "POST",
    headers: { "content-type": contentType },
    body: bytes.slice(),
  });
  await answered.arrayBuffer();
  return answered.status;
}

/** The invalid envelopes of `vectors/messages.json`, which the package ships. */
function invalidMessages(): { name: string; bytes: Uint8Array }[] {
  const file = new URL(import.meta.resolve("cronch-protocol/vectors/messages.json"));
  const { vectors } = JSON.parse(fs.readFileSync(file, "utf8")) as {
    vectors: { name: string; hex: string; valid: boolean }[];
  };
  return vectors.filter((v) => !v.valid).map((v) => ({ name: v.name, bytes: Buffer.from(v.hex, "hex") }));
}

const unsupportedOf = (result: Outcome): string[] | undefined =>
  result.type === "failure" && result.reason === "unsupported" ? cronch.notUnderstood(result) : undefined;

const same = (a: string[] | undefined, b: string[]) => JSON.stringify(a) === JSON.stringify(b);

/** One check: it throws, saying what the node did wrong, unless the node passes. */
export interface Check {
  name: string;
  run: (key: Key, peer: Peer) => Promise<void>;
}

export const checks: Check[] = [
  {
    // core.md, Section 6.2.
    name: "fetch of an unknown hash",
    run: async (key, peer) => {
      const result = await call(key, peer, { type: "fetch", hash: cronch.contentHash(freshGoal()) });
      if (result.type !== "not_found") throw new Error(`answered ${result.type}, not not_found`);
    },
  },
  {
    // core.md, Sections 6.1 and 6.2: a node that answers with a construction can serve it.
    // A failure (`unsolved` most likely) passes: the suite doesn't know what a node can solve.
    name: "solve, then fetch the construction",
    run: async (key, peer) => {
      const result = await call(key, peer, { type: "solve", goal: freshGoal() });
      if (result.type !== "construction") return;
      const hash = cronch.contentHash(result as CronchObject);
      const fetched = await call(key, peer, { type: "fetch", hash });
      if (fetched.type !== "construction")
        throw new Error(`answered the construction, then its fetch with ${fetched.type}`);
    },
  },
  {
    // core.md, Section 6.5.
    name: "an extension call it doesn't implement",
    run: async (key, peer) => {
      const result = await call(key, peer, { type: `${probe}:ping` } as unknown as Call);
      const named = unsupportedOf(result);
      if (!same(named, [probe])) throw new Error(`answered ${describe(result)}, not unsupported [${probe}]`);
    },
  },
  {
    // core.md, Section 5.2.
    name: "a call requiring an extension it doesn't implement",
    run: async (key, peer) => {
      const call = envelope(
        { type: "fetch", hash: cronch.contentHash(freshGoal()) },
        { [probe]: Uint8Array.of(0xf6) },
        [probe],
      );
      const result = resultOf(await send(key, peer, cronch.signEnvelope(call, key.secret, peer.key, false)));
      const named = unsupportedOf(result);
      if (!same(named, [probe])) throw new Error(`answered ${describe(result)}, not unsupported [${probe}]`);
    },
  },
  {
    // core.md, Section 6: an unsigned call is a call. The suite still requires the node's signature.
    name: "an unsigned call",
    run: async (key, peer) => {
      await send(key, peer, envelope({ type: "solve", goal: freshGoal() }));
    },
  },
  {
    // core.md, Section 8, and http.md, Section 3.1: discarded, answered 400.
    name: "a message that doesn't conform",
    run: async (_key, peer) => {
      for (const { name, bytes } of invalidMessages()) {
        const status = await post(peer.url, bytes);
        if (status !== 400)
          throw new Error(`answered "${name}" (messages.json) with HTTP ${status}, not 400`);
      }
    },
  },
  {
    // core.md, Section 5.1, and http.md, Section 3.1: not responded to, answered 202.
    name: "a message that isn't a call",
    run: async (_key, peer) => {
      const status = await post(peer.url, cronch.encodeEnvelope(envelope(freshGoal())));
      if (status !== 202) throw new Error(`answered an unsolicited object with HTTP ${status}, not 202`);
    },
  },
];

function describe(result: Outcome): string {
  return result.type === "failure" ? `failure ${result.reason}` : result.type;
}

/** What one check found: `failure` says what the node did wrong, and is absent if it passed. */
export interface Found {
  check: string;
  failure?: string;
}

/** Every check, run in order against `peer`, as a fresh requester key. */
export async function conformance(peer: Peer): Promise<Found[]> {
  const key = newKey();
  const found: Found[] = [];
  for (const check of checks) {
    try {
      await check.run(key, peer);
      found.push({ check: check.name });
    } catch (e) {
      let failure = e instanceof Error ? e.message : String(e);
      if (failure === "no response: HTTP 400") {
        failure +=
          ": the node discarded the call, which the suite signed for the key given. Is it the node's key?";
      }
      found.push({ check: check.name, failure });
    }
  }
  return found;
}
