// The conformance suite: a requester that sends a node real messages over HTTP and holds its
// answers to the core (spec/core.md) and the HTTP transport (spec/transports/http.md), with
// `signed/v1`. It needs nothing from the node but its URL and key.
//
// As a requester, it requires every response to be signed by the node's key (signed-v1.md,
// Section 8, lets a requester require that).

import fs from "node:fs";
import { randomBytes } from "node:crypto";
import * as cronch from "cronch-protocol";
import type { Call, CronchObject, DescriptorData, Envelope, JobResultData, Outcome } from "cronch-protocol";
import { call, fetchLog, newKey, send, wellKnown } from "./node.ts";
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

/** The node's descriptor, from `/.well-known/cronch` at the origin of its URL (http.md, Section 4). */
async function descriptorOf(peer: Peer): Promise<DescriptorData> {
  const answered = await fetch(new URL(wellKnown, peer.url));
  const bytes = new Uint8Array(await answered.arrayBuffer());
  if (answered.status !== 200) throw new Error(`answered GET ${wellKnown} with HTTP ${answered.status}, not 200`);
  const type = answered.headers.get("content-type");
  if (type !== "application/cbor") throw new Error(`served its descriptor as ${type}, not application/cbor`);
  return cronch.decodeDescriptor(bytes);
}

/**
 * A `fetch` of a fresh hash, signed by `key` for `peer`, whose encoding is exactly `size` bytes.
 * It is padded with the advisory extension `conformance-probe/v1`, whose data is a byte string of
 * zeros, which a node ignores (core.md, Section 5.2), so it is answered as the plain `fetch` is.
 */
function paddedTo(size: number, key: Key, peer: Peer): Envelope {
  const hash = cronch.contentHash(freshGoal());
  const padded = (k: number) =>
    cronch.signEnvelope(
      envelope({ type: "fetch", hash }, { [probe]: cronch.encodeCbor(new Uint8Array(k)) }),
      key.secret,
      peer.key,
      false,
    );
  // Both signatures have a fixed length, so the size grows with `k` one for one, except where the
  // byte string's header grows: a few steps settle on `size`, or show it can't be hit exactly.
  let k = 0;
  for (let step = 0; step < 4; step++) {
    const call = padded(k);
    const length = cronch.encodeEnvelope(call).length;
    if (length === size) return call;
    k = Math.max(0, k + size - length);
  }
  throw new Error(`the suite can't build a message of exactly ${size} bytes`);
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
  /** The extension the check is about, if any: it runs only if the node's descriptor lists it. */
  extension?: string;
  run: (key: Key, peer: Peer) => Promise<void>;
}

/** A unit no node counts: it is in the probe's namespace. */
export const probeUnit = `${probe}:units`;

/** Bad data, its name, and its bytes. */
type Bad = { name: string; bytes: Uint8Array };

/** A map of one key, `key`, to 16 in two bytes (0x19 0x0010), not in its shortest form (0x10). */
const sixteenInTwoBytes = (key: string) => {
  const k = new TextEncoder().encode(key);
  return Uint8Array.of(0xa1, 0x60 + k.length, ...k, 0x19, 0x00, 0x10);
};

/**
 * Each of `bad` as `namespace`'s data on an unsigned `fetch`: a node that implements the extension
 * discards each (its Section 2), so it answers HTTP 400 (http.md, Section 3.1).
 */
async function discardsBad(peer: Peer, namespace: string, bad: Bad[]) {
  for (const { name, bytes } of bad) {
    const call = envelope({ type: "fetch", hash: cronch.contentHash(freshGoal()) }, { [namespace]: bytes });
    const status = await post(peer.url, cronch.encodeEnvelope(call));
    if (status !== 400) throw new Error(`answered ${namespace} data with ${name} with HTTP ${status}, not 400`);
  }
}

/**
 * `namespace`'s data on an unsigned goal, which isn't a call: the node ignores `good` (HTTP 202),
 * but checks it first, so it discards `bad` (HTTP 400).
 */
async function ignoresOnObject(peer: Peer, namespace: string, good: Uint8Array, bad: Bad) {
  const object = (data: Uint8Array) => cronch.encodeEnvelope(envelope(freshGoal(), { [namespace]: data }));
  const ignored = await post(peer.url, object(good));
  if (ignored !== 202) throw new Error(`answered an object with ${namespace} data with HTTP ${ignored}, not 202`);
  const discarded = await post(peer.url, object(bad.bytes));
  if (discarded !== 400)
    throw new Error(`answered an object with ${namespace} data with ${bad.name} with HTTP ${discarded}, not 400`);
}

/** `deadline/v1` data of `timeout_ms` milliseconds (deadline-v1.md, Section 2). */
const deadline = (timeout: bigint) => cronch.encodeCbor({ timeout_ms: timeout });

/** `deadline/v1` data that a node implementing it must discard (deadline-v1.md, Section 2). */
const badDeadlines: Bad[] = [
  { name: "a timeout of zero", bytes: deadline(0n) },
  { name: "no timeout", bytes: cronch.encodeCbor({}) },
  { name: "a key other than timeout_ms", bytes: cronch.encodeCbor({ timeout_ms: 1000n, unit: "ms" }) },
  { name: "a timeout that isn't an integer", bytes: cronch.encodeCbor({ timeout_ms: "1000" }) },
  { name: "a timeout not in its shortest form", bytes: sixteenInTwoBytes("timeout_ms") },
];

/** `jobs/v1` data that a node implementing it must discard: it must be an empty map (jobs-v1.md, Section 2). */
const badJobs: Bad[] = [
  { name: "a key", bytes: cronch.encodeCbor({ poll: 1n }) },
  { name: "an array", bytes: cronch.encodeCbor([]) },
  { name: "an integer", bytes: cronch.encodeCbor(0n) },
];

/** `jobs/v1` calls that don't match their rule, which a node implementing it must discard (Section 5). */
const badJobCalls: { name: string; payload: unknown }[] = [
  { name: "a job identifier of 3 bytes", payload: { type: "jobs/v1:poll", job: new Uint8Array(3) } },
  { name: "a job identifier of 65 bytes", payload: { type: "jobs/v1:cancel", job: new Uint8Array(65) } },
  { name: "no job identifier", payload: { type: "jobs/v1:poll" } },
];

/** The `jobs/v1` status in `result`, or a throw saying what `result` is instead. */
function statusOf(result: Outcome, of: string): JobResultData {
  const status = result.type === "jobs/v1:status" ? cronch.jobResultOf(result) : undefined;
  if (!status) throw new Error(`answered ${of} with ${describe(result)}, not a jobs/v1:status`);
  return status;
}

/** `budget/v1` data limiting calls to `calls` (budget-v1.md, Section 2). */
const budget = (calls: bigint) => cronch.encodeCbor({ limits: { "budget/v1:calls": calls } });

/** `budget/v1` data that a node implementing it must discard (budget-v1.md, Section 2). */
const badBudgets: Bad[] = [
  { name: "no limits", bytes: cronch.encodeCbor({ limits: {} }) },
  { name: "no limits key", bytes: cronch.encodeCbor({}) },
  { name: "a key other than limits", bytes: cronch.encodeCbor({ limits: { "budget/v1:calls": 1n }, unit: "x" }) },
  { name: "a limit that isn't an integer", bytes: cronch.encodeCbor({ limits: { "budget/v1:calls": "1" } }) },
  { name: "a unit that isn't an extension name", bytes: cronch.encodeCbor({ limits: { calls: 1n } }) },
  {
    // {"limits": {"budget/v1:calls": 16}}, with 16 in two bytes.
    name: "a limit not in its shortest form",
    bytes: Uint8Array.of(0xa1, 0x66, ...new TextEncoder().encode("limits"), ...sixteenInTwoBytes("budget/v1:calls")),
  },
];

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
  {
    // http.md, Section 4.
    name: "its descriptor",
    run: async (_key, peer) => {
      const d = await descriptorOf(peer);
      if (!d.keys.includes(peer.key)) throw new Error("its descriptor doesn't list the key given");
    },
  },
  {
    // http.md, Section 3.1: a message of at most `max_message_bytes` is never answered 413.
    name: "a message at its size limit",
    run: async (key, peer) => {
      const limit = Number((await descriptorOf(peer)).max_message_bytes);
      const result = resultOf(await send(key, peer, paddedTo(limit, key, peer)));
      if (result.type !== "not_found") throw new Error(`answered ${describe(result)}, not not_found`);
    },
  },
  {
    // http.md, Section 3.1: a larger one is.
    name: "a message over its size limit",
    run: async (key, peer) => {
      const limit = Number((await descriptorOf(peer)).max_message_bytes);
      const status = await post(peer.url, cronch.encodeEnvelope(paddedTo(limit + 1, key, peer)));
      if (status !== 413) throw new Error(`answered a message of ${limit + 1} bytes with HTTP ${status}, not 413`);
    },
  },

  // deadline/v1.
  {
    // deadline-v1.md, Section 5, and core.md, Section 5.2: a node that implements it understands it.
    name: "a call requiring a deadline",
    extension: "deadline/v1",
    run: async (key, peer) => {
      const fetch = envelope({ type: "fetch", hash: cronch.contentHash(freshGoal()) });
      const required = cronch.withDeadline(fetch, 60_000n, true);
      const result = resultOf(await send(key, peer, cronch.signEnvelope(required, key.secret, peer.key, false)));
      if (result.type !== "not_found") throw new Error(`answered ${describe(result)}, not not_found`);
    },
  },
  {
    // deadline-v1.md, Section 2.
    name: "deadline data that doesn't conform",
    extension: "deadline/v1",
    run: (_key, peer) => discardsBad(peer, "deadline/v1", badDeadlines),
  },
  {
    // deadline-v1.md, Section 3.
    name: "a deadline on a message that isn't a call",
    extension: "deadline/v1",
    run: (_key, peer) => ignoresOnObject(peer, "deadline/v1", deadline(60_000n), badDeadlines[0]),
  },

  // budget/v1.
  {
    // budget-v1.md, Section 5, and core.md, Section 5.2: a node that implements it understands it.
    name: "a call requiring a budget",
    extension: "budget/v1",
    run: async (key, peer) => {
      const fetch = envelope({ type: "fetch", hash: cronch.contentHash(freshGoal()) });
      const required = cronch.withBudget(fetch, { limits: { "budget/v1:calls": 10n } }, true, []);
      const result = resultOf(await send(key, peer, cronch.signEnvelope(required, key.secret, peer.key, false)));
      if (result.type !== "not_found") throw new Error(`answered ${describe(result)}, not not_found`);
    },
  },
  {
    // budget-v1.md, Section 5: a required unit it doesn't count is a requirement it doesn't
    // understand. No node counts the probe's unit: its namespace is the probe's.
    name: "a budget requiring a unit it doesn't count",
    extension: "budget/v1",
    run: async (key, peer) => {
      const fetch = envelope({ type: "fetch", hash: cronch.contentHash(freshGoal()) });
      const required = cronch.withBudget(fetch, { limits: { [probeUnit]: 1n } }, false, [probeUnit]);
      const result = resultOf(await send(key, peer, cronch.signEnvelope(required, key.secret, peer.key, false)));
      const named = unsupportedOf(result);
      if (!same(named, [probeUnit])) throw new Error(`answered ${describe(result)}, not unsupported [${probeUnit}]`);
    },
  },
  {
    // budget-v1.md, Section 2.
    name: "budget data that doesn't conform",
    extension: "budget/v1",
    run: (_key, peer) => discardsBad(peer, "budget/v1", badBudgets),
  },
  {
    // budget-v1.md, Section 4.
    name: "a budget on a message that isn't a call",
    extension: "budget/v1",
    run: (_key, peer) => ignoresOnObject(peer, "budget/v1", budget(10n), badBudgets[0]),
  },

  // jobs/v1.
  {
    // jobs-v1.md, Section 4.
    name: "a poll or a cancel of an unknown job",
    extension: "jobs/v1",
    run: async (key, peer) => {
      for (const kind of ["poll", "cancel"] as const) {
        const result = await call(key, peer, cronch.jobCall({ kind, job: randomBytes(16) }));
        if (result.type !== "failure" || result.reason !== "jobs/v1:unknown_job" || "detail" in result)
          throw new Error(`answered a ${kind} of an unknown job with ${describe(result)}, not jobs/v1:unknown_job`);
      }
    },
  },
  {
    // jobs-v1.md, Sections 3 to 5: a node may answer a solve as the core does. If it answers with
    // a job, a poll and then a cancel of it, signed by the same key, are answered with its status.
    name: "a solve that offers jobs",
    extension: "jobs/v1",
    run: async (key, peer) => {
      const solve = cronch.offerJobs(envelope({ type: "solve", goal: freshGoal() }));
      const result = resultOf(await send(key, peer, cronch.signEnvelope(solve, key.secret, peer.key, false)));
      if (result.type !== "jobs/v1:job") return;
      const job = cronch.jobResultOf(result) as Extract<JobResultData, { kind: "job" }>;
      statusOf(await call(key, peer, cronch.jobCall({ kind: "poll", job: job.id })), "a poll of its job");
      statusOf(await call(key, peer, cronch.jobCall({ kind: "cancel", job: job.id })), "a cancel of its job");
    },
  },
  {
    // jobs-v1.md, Section 2.
    name: "jobs data that doesn't conform",
    extension: "jobs/v1",
    run: (_key, peer) => discardsBad(peer, "jobs/v1", badJobs),
  },
  {
    // jobs-v1.md, Section 2: ignored on a message that isn't a solve, after its data is checked.
    name: "jobs data on a message that isn't a call",
    extension: "jobs/v1",
    run: (_key, peer) => ignoresOnObject(peer, "jobs/v1", cronch.encodeCbor({}), badJobs[0]),
  },
  {
    // jobs-v1.md, Section 5: discarded, answered 400.
    name: "a job call that doesn't conform",
    extension: "jobs/v1",
    run: async (_key, peer) => {
      for (const { name, payload } of badJobCalls) {
        const status = await post(peer.url, cronch.encodeEnvelope(envelope(payload as Call)));
        if (status !== 400) throw new Error(`answered a job call with ${name} with HTTP ${status}, not 400`);
      }
    },
  },

  // exchange/v1.
  {
    // exchange-v1.md, Sections 9.2 and 9.4, and http.md, Section 4: each log its descriptor lists
    // is read from 0, page by page, until a page is empty; each page answers its read, is signed
    // by the node with signed/v1 required, and the first is the log's first entry; the entries
    // are a log a reader accepts, whose host is the node's key. A node that lists no log passes.
    name: "its logs",
    extension: "exchange/v1",
    run: async (key, peer) => {
      for (const log of await logsOf(peer)) await fetchLog(key, peer, log);
    },
  },
  {
    // exchange-v1.md, Section 9.1: a commit to its first log is refused, or answered with the
    // entry it appended, whose body is the commit's envelope as sent; read from 0, the log has
    // that entry, byte for byte.
    name: "a commit to its log",
    extension: "exchange/v1",
    run: async (key, peer) => {
      const [log] = await logsOf(peer);
      if (log === undefined) return;
      const commit = cronch.logCommit(log, cronch.contentHash(freshGoal()));
      const request = cronch.signEnvelope(envelope(commit), key.secret, peer.key, false);
      const result = resultOf(await send(key, peer, request));
      if (result.type === "failure" && result.reason === "refused") return;
      if (result.type !== "exchange/v1:entry") throw new Error(`answered a commit with ${describe(result)}, not an entry`);
      const entry = cronch.encodeCbor(result as never);
      const { body } = cronch.decodeCbor(entry) as { body: Uint8Array };
      if (!sameBytes(body, cronch.encodeEnvelope(request))) {
        throw new Error("answered a commit with an entry whose body isn't the commit's envelope");
      }
      const after = await fetchLog(key, peer, log);
      if (!after.some((e) => sameBytes(e, entry))) {
        throw new Error(`answered a commit with an entry, but its log of ${after.length} entries doesn't have it`);
      }
    },
  },
  {
    // exchange-v1.md, Section 9.4: a node that doesn't host the log answers `refused`.
    name: "a read of a log it doesn't host",
    extension: "exchange/v1",
    run: async (key, peer) => {
      const result = await call(key, peer, cronch.logRead(cronch.contentHash(freshGoal()), 0n));
      if (result.type !== "failure" || result.reason !== "refused")
        throw new Error(`answered a read of a log it doesn't host with ${describe(result)}, not refused`);
    },
  },
];

/** The logs `peer`'s descriptor lists (http.md, Section 4): none if it lists no `logs`. */
const logsOf = async (peer: Peer) => (await descriptorOf(peer)).logs ?? [];

const sameBytes = (a: Uint8Array, b: Uint8Array) => Buffer.compare(a, b) === 0;

function describe(result: Outcome): string {
  return result.type === "failure" ? `failure ${result.reason}` : result.type;
}

/**
 * What one check found: `failure` says what the node did wrong, and is absent if it passed.
 * `skipped` says why the check didn't run: the node doesn't list its extension.
 */
export interface Found {
  check: string;
  failure?: string;
  skipped?: string;
}

/**
 * Every check, run in order against `peer`, as a fresh requester key. A check of an extension runs
 * only if the node's descriptor lists that extension.
 */
export async function conformance(peer: Peer): Promise<Found[]> {
  const key = newKey();
  const found: Found[] = [];
  let extensions: string[] = [];
  try {
    extensions = (await descriptorOf(peer)).extensions;
  } catch {} // "its descriptor" fails, and says why
  for (const check of checks) {
    if (check.extension !== undefined && !extensions.includes(check.extension)) {
      found.push({ check: check.name, skipped: `its descriptor doesn't list ${check.extension}` });
      continue;
    }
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
