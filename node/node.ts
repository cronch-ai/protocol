// A minimal reference node: the core's two calls, `solve` and `fetch` (spec/core.md, Section 6),
// over the HTTP transport (spec/transports/http.md, Section 3), with `signed/v1` signatures. It
// uses only the `cronch-protocol` package: every encoding, hash and signature is the package's.

import fs from "node:fs";
import http from "node:http";
import { randomBytes } from "node:crypto";
import * as cronch from "cronch-protocol";
import type {
  Call,
  CborValue,
  CronchObject,
  EffectsEntryData,
  EffectsOutcomeData,
  EffectsRunData,
  Envelope,
  JobCallData,
  JobResultData,
  Hash,
  Lean4Action,
  Lean4Library,
  Outcome,
  SecretKeyData,
} from "cronch-protocol";

cronch.initSync({
  module: fs.readFileSync(new URL(import.meta.resolve("cronch-protocol/cronch_protocol.wasm"))),
});

/**
 * The extensions this node implements (core.md, Section 5.2). A node that hosts a log implements
 * `exchange/v1` as well (`implementedBy`).
 */
export const implemented = ["budget/v1", "deadline/v1", "jobs/v1", "signed/v1"];

/** The extensions `node` implements: `implemented`, and `exchange/v1` if it hosts a log. */
export function implementedBy(node: Node): string[] {
  return node.log ? [...implemented, "exchange/v1"].sort() : implemented;
}

/**
 * The extension names this node understands as requirements: the `budget/v1` units it counts
 * (budget-v1.md, Section 5). It sends no calls of its own, so it counts `budget/v1:calls` exactly:
 * it consumes none, and never exceeds a limit.
 */
export const understood = ["budget/v1:calls"];

/** A `signed/v1` key: its private seeds and its public text form. */
export interface Key {
  secret: SecretKeyData;
  public: string;
}

/** A fresh key with both of `signed/v1`'s algorithms. */
export function newKey(): Key {
  const secret = { Ed25519: randomBytes(32), "ML-DSA-65": randomBytes(32) };
  return { secret, public: cronch.publicKey(secret) };
}

export type Goal = Extract<Call, { type: "solve" }>["goal"];
export type Construction = Extract<CronchObject, { type: "construction" }>;
export type Failure = Extract<Outcome, { type: "failure" }>;

/**
 * The failure a `solve` returns to refuse a call that isn't signed by a key it accepts
 * (signed-v1.md, Section 7). It carries no `detail`.
 */
export const signatureRequired: Failure = Object.freeze({ type: "failure", reason: "signed/v1:required" });

/** What a node answers with, and what it serves to `fetch`. */
export interface Node {
  /** Signs every response, for the caller's key if the call was signed. */
  key: Key;
  /** The objects `fetch` serves, by content hash. */
  objects: Map<Hash, CronchObject>;
  /**
   * A construction for `goal`, a failure, or `undefined` for none (answered `unsolved`). `signer` is
   * the key that signed the call, already verified, or `undefined` if the call is unsigned: return
   * `signatureRequired` to refuse a call whose signer you don't accept.
   */
  solve: (
    goal: Goal,
    signer: string | undefined,
  ) => Construction | Failure | undefined | Promise<Construction | Failure | undefined>;
  /** The log it hosts, if any (`hostLog`). */
  log?: Log;
  /**
   * The languages it declares in its descriptor, by content hash. A `solve` need not carry them, or
   * what they link (core.md, Section 6.1).
   */
  languages?: Hash[];
}

/**
 * An `exchange/v1` log that a node hosts (exchange-v1.md, Section 9): the encodings of its
 * entries, in order. It answers a read with at most `page` bytes of entries, but always at least
 * one entry while there are more.
 */
export interface Log {
  entries: Uint8Array[];
  page: number;
}

/** The most bytes of entries a node answers one read with, unless its log says otherwise. */
export const pageBytes = 64 * 1024;

/** The reveal deadline of the logs `hostLog` opens: 60 s, in milliseconds (its clock's quantum). */
export const revealMs = 60_000n;

/**
 * A new log that `node` hosts, signed by its key, opened now: from here on it lists the log in its
 * descriptor, implements `exchange/v1`, and appends each offer of a bounty, commit, reveal and head
 * that names the log (exchange-v1.md, Section 9.1). Returns the log's name, the hash of its first
 * entry.
 */
export function hostLog(node: Node, page = pageBytes): Hash {
  const opened = cronch.openLog(node.key.public, revealMs, undefined, BigInt(Date.now()));
  node.log = { entries: [opened], page };
  return cronch.hashOf(opened);
}

const nameOf = (log: Log) => cronch.hashOf(log.entries[0]);

/**
 * The entries of `log` from the position `from` that answer a read: as many as fit in `log.page`
 * bytes, but at least one if there are any (exchange-v1.md, Section 9.4).
 */
export function page(log: Log, from: bigint): Uint8Array[] {
  const page: Uint8Array[] = [];
  let bytes = 0;
  for (let at = from; at < BigInt(log.entries.length); at++) {
    const entry = log.entries[Number(at)];
    if (page.length > 0 && bytes + entry.length > log.page) break;
    page.push(entry);
    bytes += entry.length;
  }
  return page;
}

/**
 * The answer of `node`'s log to a call of `exchange/v1`, or to a `solve` that carries
 * `exchange/v1` data: the entry it appends, for an offer of a bounty, a commit, a reveal or a
 * head that names its log; its entries, for a read of it; and `refused` for anything else
 * (Section 9.1 lets a host refuse any call), including a call it can't append because a reader
 * would then reject the log. `bytes` is the envelope's encoding as it was received.
 */
function logResult(log: Log, envelope: Envelope, bytes: Uint8Array): Outcome {
  const read = cronch.logReadOf(envelope);
  if (read) {
    if (read.log !== nameOf(log)) return failure("refused");
    return cronch.logEntries(read.log, read.from, page(log, read.from));
  }
  const appended = cronch.exchangeCallOf(envelope);
  if (appended?.log !== nameOf(log)) return failure("refused");
  const { time: last } = cronch.decodeCbor(log.entries.at(-1)!) as { time: bigint };
  const now = BigInt(Date.now());
  try {
    const entry = cronch.appendEntry(log.entries, now > last ? now : last, bytes);
    log.entries.push(entry);
    return cronch.entryResult(entry);
  } catch {
    return failure("refused");
  }
}

/** Whether `envelope` is a call of `exchange/v1`, or a `solve` that carries its data. */
function aboutExchange(envelope: Envelope, call: Call): boolean {
  return call.type.startsWith("exchange/v1:") || (call.type === "solve" && "exchange/v1" in envelope.ext);
}

/**
 * A `solve`'s goal and the objects it carries, stored in `node` for `fetch` (core.md, Section 6.1).
 * The package has already refused a `solve` whose objects aren't in order or reachable from its goal.
 */
function keepCarried(node: Node, solve: Extract<Call, { type: "solve" }>) {
  if (!solve.objects) return;
  put(node, solve.goal);
  for (const object of solve.objects) put(node, object);
}

/** `object` stored in `node` for `fetch`, by its content hash. */
export function put(node: Node, object: CronchObject): Hash {
  const hash = cronch.contentHash(object);
  node.objects.set(hash, object);
  return hash;
}

/** An HTTP answer to one message (http.md, Section 3.1). */
export type Answer = { status: 200; body: Uint8Array } | { status: 202 } | { status: 400 };

function isCall(payload: Envelope["payload"]): payload is Call {
  return payload.type === "solve" || payload.type === "fetch" || payload.type.includes(":");
}

function failure(reason: string, detail?: Uint8Array): Outcome {
  return detail ? { type: "failure", reason, detail } : { type: "failure", reason };
}

/**
 * The content hashes `node` lacks that it can name from `goal`: links of the goal, and links of
 * objects it has that the goal reaches, each once (core.md, Section 6.1). It counts as had
 * its languages, and the goal's own language, which is its to support or not (`unsupported`), not
 * an object to carry.
 */
export function lacking(node: Node, goal: Goal): Hash[] {
  const had = new Set<Hash>([...(node.languages ?? []), goal.language]);
  const seen = new Set<Hash>();
  const lacks: Hash[] = [];
  const next = cronch.linksOf(goal);
  for (let hash = next.pop(); hash !== undefined; hash = next.pop()) {
    if (seen.has(hash) || had.has(hash)) continue;
    seen.add(hash);
    const object = node.objects.get(hash);
    if (object) next.push(...cronch.linksOf(object));
    else lacks.push(hash);
  }
  return lacks;
}

/** The objects of `node` that `from` reaches, `from` included, but nothing in `known`. */
function reach(node: Node, from: Hash[], known = new Set<Hash>()): Set<Hash> {
  const reached = new Set<Hash>();
  const next = [...from];
  for (let hash = next.pop(); hash !== undefined; hash = next.pop()) {
    const object = known.has(hash) || reached.has(hash) ? undefined : node.objects.get(hash);
    if (!object) continue;
    reached.add(hash);
    next.push(...cronch.linksOf(object));
  }
  return reached;
}

/**
 * What the answer `construction` to a `solve` of `goal` carries: every object of `node` it reaches,
 * but those the requester has, which `goal`, its language and the node's languages reach (core.md,
 * Section 6).
 */
export function carriedWith(node: Node, goal: Goal, construction: Construction): CronchObject[] {
  const known = reach(node, [...(node.languages ?? []), goal.language, ...cronch.linksOf(goal)]);
  known.add(cronch.contentHash(goal));
  return [...reach(node, cronch.linksOf(construction), known)].map((hash) => node.objects.get(hash)!);
}

/**
 * The result of a call whose requirements this node understands (core.md, Sections 6.1, 6.2 and
 * 6.5). A `solve` it has no answer for, whose goal links objects it lacks, is answered `missing`.
 */
async function resultOf(node: Node, call: Call, signer: string | undefined): Promise<Outcome> {
  if (call.type === "solve") {
    keepCarried(node, call);
    const result = await node.solve(call.goal, signer);
    if (result) return result;
    const lacks = lacking(node, call.goal);
    return lacks.length > 0 ? cronch.missingObjects(lacks) : failure("unsolved");
  }
  if (call.type === "fetch") {
    return node.objects.get(call.hash) ?? { type: "not_found" };
  }
  throw new Error(`${call.type}: unsupportedRequirements answers every extension call but jobs/v1's`);
}

/**
 * `result`, unless the call's `deadline/v1` timeout of `timeout` milliseconds elapses first:
 * then the failure `deadline/v1:expired` (deadline-v1.md, Section 5).
 */
async function within(timeout: bigint | undefined, result: Promise<Outcome>): Promise<Outcome> {
  // setTimeout fires at once for a delay past 2^31 - 1 ms (about 24 days): no wait is that long.
  if (timeout === undefined || timeout > 2_147_483_647n) return result;
  let timer: NodeJS.Timeout | undefined;
  const expired = new Promise<Outcome>((resolve) => {
    timer = setTimeout(() => resolve(failure("deadline/v1:expired")), Number(timeout));
  });
  try {
    return await Promise.race([result, expired]);
  } finally {
    clearTimeout(timer);
  }
}

/** The result of a call whose requirements this node understands, under its deadline. */
async function resultFor(
  node: Node,
  envelope: Envelope,
  bytes: Uint8Array,
  call: Call,
  signer: string | undefined,
): Promise<Outcome> {
  if (node.log && aboutExchange(envelope, call)) return logResult(node.log, envelope, bytes);
  const jobCall = cronch.jobCallOf(envelope);
  if (jobCall) return aboutJob(node, signer, jobCall);
  const result = within(cronch.deadlineOf(envelope), resultOf(node, call, signer));
  if (call.type === "solve" && cronch.jobsOffered(envelope)) return startJob(node, signer, result);
  return result;
}

/** A job (jobs-v1.md): who may ask about it, and its status once it is done. */
interface Job {
  signer: string | undefined;
  done?: Extract<JobResultData, { kind: "finished" | "failed" }>;
}

/** Each node's jobs, by the hex of their identifiers. */
const jobsOf = new WeakMap<Node, Map<string, Job>>();

/**
 * A job working on `result`, the `solve`'s result, answered at once with its identifier. A
 * construction is kept for `fetch`, as the job's head.
 */
function startJob(node: Node, signer: string | undefined, result: Promise<Outcome>): Outcome {
  const id = randomBytes(16);
  const job: Job = { signer };
  if (!jobsOf.has(node)) jobsOf.set(node, new Map());
  jobsOf.get(node)!.set(id.toString("hex"), job);
  result.then((outcome) => {
    if (job.done) return; // cancelled
    job.done =
      outcome.type === "failure"
        ? { kind: "failed", failure: outcome as Failure }
        : { kind: "finished", head: put(node, outcome as CronchObject) };
  }, () => {
    job.done ??= { kind: "failed", failure: failure("unsolved") as Failure };
  });
  return cronch.jobResult({ kind: "job", id });
}

/**
 * The answer to a `poll` or a `cancel` (jobs-v1.md, Sections 4 to 6.1). A job is answered only to
 * the key that signed its `solve`, or to anyone if it was unsigned; to any other caller it is
 * unknown. A cancelled job that has no result is done with the failure `unsolved`.
 */
function aboutJob(node: Node, signer: string | undefined, call: JobCallData): Outcome {
  const job = jobsOf.get(node)?.get(Buffer.from(call.job).toString("hex"));
  if (!job || (job.signer !== undefined && job.signer !== signer)) return failure("jobs/v1:unknown_job");
  if (call.kind === "cancel" && !job.done) job.done = { kind: "failed", failure: failure("unsolved") as Failure };
  return cronch.jobResult(job.done ?? { kind: "running" });
}

/** How `node` answers the bytes of one message: core.md, Section 8, in order. */
export async function answer(node: Node, bytes: Uint8Array): Promise<Answer> {
  let envelope: Envelope;
  let signer: string | undefined;
  try {
    envelope = cronch.decodeEnvelope(bytes);
    cronch.checkExtensions(envelope);
    signer = cronch.verifyEnvelope(envelope, [node.key.public]);
    if (node.log) cronch.exchangeCallOf(envelope); // throws for exchange/v1 data it must discard
  } catch {
    return { status: 400 };
  }
  const unsupported = cronch.unsupportedRequirements(envelope, implementedBy(node), understood);
  const payload = envelope.payload;
  if (!isCall(payload)) return { status: unsupported ? 400 : 202 };
  const result = unsupported ?? (await resultFor(node, envelope, bytes, payload, signer));
  const objects =
    payload.type === "solve" && result.type === "construction"
      ? carriedWith(node, payload.goal, result as Construction)
      : [];
  const response: Envelope = {
    type: "envelope",
    nonce: randomBytes(16),
    payload: { type: "response", request: cronch.requestHash(envelope), result, ...(objects.length > 0 && { objects }) },
    ext: {},
    required: [],
  };
  // An entry, or a read's entries, is sent with `signed/v1` required (exchange-v1.md, 9.1 and 9.4).
  const { type } = result;
  const required = type === "exchange/v1:entry" || type === "exchange/v1:entries";
  const signed = cronch.signEnvelope(response, node.key.secret, signer ?? null, required);
  return { status: 200, body: cronch.encodeEnvelope(signed) };
}

/** The most bytes a message may have: larger ones are answered `413 Content Too Large`. */
export const maxMessage = 16 * 1024 * 1024;

/** The path of a node's descriptor at its origin (http.md, Section 4). */
export const wellKnown = "/.well-known/cronch";

/**
 * The encoding of `node`'s descriptor, with `endpoint` as its endpoint (http.md, Section 4). Throws
 * a `CronchError` for an endpoint that is neither `https` nor `http` on a loopback authority.
 */
export function descriptor(node: Node, endpoint: string): Uint8Array {
  return cronch.encodeDescriptor({
    endpoint,
    versions: [1n],
    extensions: implementedBy(node),
    languages: node.languages ?? [],
    keys: [node.key.public],
    max_message_bytes: BigInt(maxMessage),
    ...(node.log ? { logs: [nameOf(node.log)] } : {}),
  });
}

/**
 * Serves `node` at `http://<host>:<port>/` until `close` is called, and its descriptor at
 * `/.well-known/cronch` if `host` is a loopback address. Port 0 picks a free one.
 */
export function serve(
  node: Node,
  port = 0,
  host = "127.0.0.1",
): Promise<{ url: string; close: () => void }> {
  let described: Uint8Array | undefined;
  const server = http.createServer(async (request, response) => {
    if (request.method === "GET" && request.url === wellKnown && described) {
      return response.writeHead(200, { "content-type": "application/cbor" }).end(described);
    }
    if (request.method !== "POST" || request.url !== "/") return response.writeHead(404).end();
    if (request.headers["content-type"] !== "application/cbor") return response.writeHead(415).end();
    const parts: Buffer[] = [];
    let size = 0;
    for await (const part of request) {
      size += part.length;
      if (size > maxMessage) return response.writeHead(413).end();
      parts.push(part);
    }
    const answered = await answer(node, new Uint8Array(Buffer.concat(parts)));
    if (answered.status !== 200) return response.writeHead(answered.status).end();
    response.writeHead(200, { "content-type": "application/cbor" }).end(answered.body);
  });
  return new Promise((resolve) => {
    server.listen(port, host, () => {
      const address = server.address();
      const bound = typeof address === "object" && address ? address.port : port;
      const url = `http://${host}:${bound}/`;
      try {
        described = descriptor(node, url);
      } catch {}
      resolve({ url, close: () => server.close() });
    });
  });
}

/** Another node: where it receives messages, and the key it must sign its responses with. */
export interface Peer {
  url: string;
  key: string;
}

/**
 * Whether `result` is permitted for the call `request` carries (core.md, Sections 6.3 and 6.5): a
 * `solve` that offers jobs also permits `jobs/v1:job` (jobs-v1.md, Section 3).
 */
function permitted(request: Envelope, result: Outcome): boolean {
  const call = request.payload as Call;
  if (result.type === "failure") return true;
  if (call.type === "solve") {
    return result.type === "construction" || (result.type === "jobs/v1:job" && cronch.jobsOffered(request));
  }
  if (call.type === "fetch") return !result.type.includes(":");
  // An extension call permits a failure and its own extension's results.
  const namespace = (type: string) => type.slice(0, type.indexOf(":"));
  return result.type.includes(":") && namespace(result.type) === namespace(call.type);
}

/**
 * `call`, signed by `key` for `peer`, sent to `peer`, and its result, after the checks the core
 * and `signed/v1` require of a requester: the response is signed by `peer.key`, answers this call
 * (its `request` is this call's request hash), has a result permitted for this call, and, for
 * `fetch`, is the object with the hash asked for. Throws if any check fails, or for no response.
 *
 * A construction that `solve` returns is not checked against its goal: before relying on it, the
 * requester checks it, or trusts a check receipt of it (core.md, Section 6.3).
 */
export async function call(key: Key, peer: Peer, payload: Call): Promise<Outcome> {
  const request = cronch.signEnvelope(
    { type: "envelope", nonce: randomBytes(16), payload, ext: {}, required: [] },
    key.secret,
    peer.key,
    false,
  );
  const result = resultIn(await send(key, peer, request));
  if (payload.type === "fetch" && result.type !== "failure" && result.type !== "not_found") {
    if (cronch.contentHash(result as CronchObject) !== payload.hash) {
      throw new Error("the fetched object isn't the one asked for");
    }
  }
  return result;
}

/**
 * `request`, an envelope already signed (or left unsigned) by its sender, sent to `peer`, and its
 * response, after every check of `call`'s but the fetched object's hash.
 */
export async function send(key: Key, peer: Peer, request: Envelope): Promise<Envelope> {
  const sent = await fetch(peer.url, {
    method: "POST",
    headers: { "content-type": "application/cbor", accept: "application/cbor" },
    body: cronch.encodeEnvelope(request).slice(),
  });
  if (sent.status !== 200) throw new Error(`no response: HTTP ${sent.status}`);
  const response = cronch.decodeEnvelope(new Uint8Array(await sent.arrayBuffer()));
  cronch.checkExtensions(response);
  if (cronch.verifyEnvelope(response, [key.public]) !== peer.key) {
    throw new Error("the response isn't signed by the peer's key");
  }
  if (response.payload.type !== "response" || response.payload.request !== cronch.requestHash(request)) {
    throw new Error("the response doesn't answer this call");
  }
  const result = response.payload.result;
  const payload = request.payload as Call;
  if (!permitted(request, result)) throw new Error(`a ${payload.type} doesn't permit the result ${result.type}`);
  cronch.notUnderstood(result); // throws if an `unsupported` failure's detail isn't a list of requirements
  cronch.lacks(result); // throws if a `missing` failure has no detail, or one that isn't a list of hashes
  return response;
}

/**
 * The entries of the log named `log` that `peer` hosts, read from 0 a page at a time until a page
 * is empty (exchange-v1.md, Section 9.4), then read as a log (Section 9.2), whose host must be
 * `peer.key`. Throws for a failure, a page that a reader discards, or a log that a reader rejects.
 */
export async function fetchLog(key: Key, peer: Peer, log: Hash): Promise<Uint8Array[]> {
  const entries: Uint8Array[] = [];
  for (;;) {
    const read = cronch.logRead(log, BigInt(entries.length));
    const request = cronch.signEnvelope(
      { type: "envelope", nonce: randomBytes(16), payload: read, ext: {}, required: [] },
      key.secret,
      peer.key,
      false,
    );
    const response = await send(key, peer, request);
    const page = cronch.acceptLogEntries(request, response, peer.key);
    if (!page) {
      const result = resultIn(response);
      const what = result.type === "failure" ? `failure ${result.reason}` : result.type;
      throw new Error(`answered a read of ${log} from ${entries.length} with ${what}`);
    }
    if (page.entries.length === 0) break;
    entries.push(...page.entries);
  }
  if (cronch.readLog(entries).host !== peer.key) throw new Error("the log's host isn't the peer");
  return entries;
}

const resultIn = (response: Envelope) => (response.payload as { result: Outcome }).result;

/** A run that `peer` answered with an outcome: the run's envelope, and the outcome's fields. */
export interface Ran {
  request: Envelope;
  outcome: EffectsOutcomeData;
}

/**
 * `run` sent to `peer`, as its runner, signed by `key` as the run's principal (effects-v1.md,
 * Section 5.1), and the outcome, or the failure `peer` answered with. On top of `call`'s checks, it
 * throws unless the outcome is of this run and this program, its signatures verify under its
 * `runner`, and its `runner` is `peer.key` (Section 5.2).
 *
 * The outcome is the runner's attestation, not a checked result: `checkTranscript` checks the
 * transcript it commits to.
 */
export async function run(key: Key, peer: Peer, data: EffectsRunData): Promise<Ran | Failure> {
  const request = cronch.effectsRunEnvelope(data, randomBytes(16), key.secret, peer.key);
  const response = await send(key, peer, request);
  const result = resultIn(response);
  if (result.type === "failure") return result as Failure;
  const accepted = cronch.effectsAccept(request, response); // throws for another run, program or signer
  const outcome = cronch.effectsOutcomeOf(accepted as Outcome);
  if (outcome.runner !== peer.key) throw new Error("the outcome names another runner");
  return { request, outcome };
}

/** One use of a program's goal: an effect signature, and the operations of it the program may request. */
export interface Use {
  signature: Hash;
  operations: string[];
}

const same = (a: CborValue, b: CborValue) =>
  Buffer.compare(cronch.encodeCbor(a), cronch.encodeCbor(b)) === 0;

/**
 * The entries of `ran`'s transcript, decoded, if `entries` (their encodings, in order) are that
 * transcript (effects-v1.md, Section 6.1). Throws unless:
 *
 * 1. their head is the one the outcome signs;
 * 2. the first is `started`, with the run's request hash, program and input;
 * 3. then requests and answers alternate, each request names the signature of one of `uses` (the
 *    program goal's uses) and one of its operations, and the run's grant permits that operation of
 *    that signature (Section 4);
 * 4. the last is `halted` with the outcome's result, after an answer, or `stopped` with the
 *    outcome's reason.
 *
 * It doesn't replay the transcript (Section 6.2; `replay` does), so it doesn't confirm that the
 * program made these requests, only that the runner says it did, and that the grant allowed them.
 */
export function checkTranscript(ran: Ran, uses: Use[], entries: Uint8Array[]): EffectsEntryData[] {
  const head = cronch.effectsTranscriptHead(entries);
  const signed = ran.outcome.transcript;
  if (head.size !== signed.size || Buffer.compare(head.root, signed.root) !== 0) {
    throw new Error("the entries aren't the transcript the outcome signs");
  }
  const run = cronch.effectsRunOf(ran.request)!;
  const decoded = entries.map((e) => cronch.effectsDecodeEntry(e));
  const [first, ...rest] = decoded;
  if (
    first?.type !== "effects/v1:started" ||
    first.run !== cronch.requestHash(ran.request) ||
    first.program !== run.program ||
    !same(first.input, run.input)
  ) {
    throw new Error("the transcript doesn't start this run");
  }
  const last = rest.pop();
  let awaiting = false; // whether the last request has no answer yet
  for (const entry of rest) {
    if (entry.type === "effects/v1:requested" && !awaiting) {
      const inGoal = uses.some((u) => u.signature === entry.signature && u.operations.includes(entry.operation));
      const permitted = run.grant.some(
        (p) => p.signature === entry.signature && p.operations.includes(entry.operation),
      );
      if (!inGoal || !permitted) {
        throw new Error(`the transcript requests ${entry.operation} of ${entry.signature}, outside the goal or the grant`);
      }
      awaiting = true;
    } else if (entry.type === "effects/v1:answered" && awaiting) {
      awaiting = false;
    } else {
      throw new Error(`the transcript has ${entry.type} out of order`);
    }
  }
  const end = ran.outcome.end;
  const ended =
    (last?.type === "effects/v1:halted" && !awaiting && "result" in end && same(last.result, end.result)) ||
    (last?.type === "effects/v1:stopped" &&
      "stopped" in end &&
      same(last.reason as unknown as CborValue, end.stopped as unknown as CborValue));
  if (!ended) throw new Error("the transcript doesn't end as the outcome says");
  return decoded;
}

/**
 * A lean4 checker: whether it accepts `construction` against `goal` (core.md, Section 7). Any
 * checker the node trusts will do, such as Lean's kernel run locally, or a checker node it calls.
 */
export type Check = (construction: Construction, goal: Goal) => Promise<boolean>;

/** What a node needs to step lean4 programs: the library in the program's language, and a checker. */
export interface Programs {
  library: Lean4Library;
  check: Check;
}

/**
 * Whether `action` is the next action of `machine`, started with `input` and resumed with each of
 * `responses` (lean4.md, Section 10.4): whether `check` accepts `@Eq.refl ⌜action⌝` against the
 * step goal. This, not the evaluator that proposed `action`, decides it.
 */
export async function isNextAction(
  programs: Programs,
  machine: unknown,
  input: CborValue,
  responses: CborValue[],
  action: Lean4Action,
): Promise<boolean> {
  const goal = cronch.lean4StepGoal(machine, input, responses, action, programs.library);
  const construction = cronch.lean4StepConstruction(action, programs.library) as Construction;
  return programs.check(construction, goal as Goal);
}

/** Proposes a machine's next action: any evaluator, such as code that a Lean release compiles. */
export type Evaluate = (machine: unknown, input: CborValue, responses: CborValue[]) => Promise<Lean4Action>;

/** Performs a request and returns its response. */
export type Perform = (signature: Hash, operation: string, args: CborValue) => Promise<CborValue>;

/**
 * Runs `program`, a construction of `goal` that a checker the caller trusts has accepted, on
 * `input`, and returns the trace's events as transcript entries (without `started`). At each step
 * `evaluate` proposes the action, `isNextAction` confirms it, and a request is performed only if
 * one of the goal's uses names its signature and operation (effects-v1.md, Section 8.2, check 1).
 * It stops with `refused` when a proposed action isn't the machine's (Section 8.3), and with
 * `effects/v1:denied` for a request outside the uses. Grants, budgets and executors are the
 * caller's: `perform` is where they go.
 */
export async function execute(
  programs: Programs,
  program: Construction,
  goal: Goal,
  input: CborValue,
  evaluate: Evaluate,
  perform: Perform,
): Promise<EffectsEntryData[]> {
  const uses = cronch.lean4ProgramUses(goal as CronchObject, programs.library);
  const machine = cronch.lean4ProgramMachine(program, programs.library);
  const entries: EffectsEntryData[] = [];
  const responses: CborValue[] = [];
  const stop = (reason: string): EffectsEntryData[] => {
    entries.push({ type: "effects/v1:stopped", reason: { reason } });
    return entries;
  };
  for (;;) {
    const action = await evaluate(machine, input, responses);
    if (!(await isNextAction(programs, machine, input, responses, action))) return stop("refused");
    if ("halt" in action) {
      entries.push({ type: "effects/v1:halted", result: action.halt });
      return entries;
    }
    const [signature, operation, args] = action.request;
    entries.push({ type: "effects/v1:requested", signature, operation, args });
    if (!uses.some(([s, ops]) => s === signature && ops.includes(operation))) return stop("effects/v1:denied");
    const response = await perform(signature, operation, args);
    entries.push({ type: "effects/v1:answered", response });
    responses.push(response);
  }
}

/**
 * Throws unless `entries`, a transcript's decoded entries, replay for `program` (effects-v1.md,
 * Section 6.2): from the input of its `started` entry, each `requested` or `halted` entry is the
 * machine's next action (`isNextAction`), and each `answered` entry's response resumes it. A
 * transcript that ends in `stopped` replays if the entries before it do.
 */
export async function replay(programs: Programs, program: Construction, entries: EffectsEntryData[]): Promise<void> {
  const machine = cronch.lean4ProgramMachine(program, programs.library);
  const [first, ...rest] = entries;
  if (first?.type !== "effects/v1:started") throw new Error("the transcript doesn't start a run");
  const responses: CborValue[] = [];
  let awaiting = false; // whether the last action is a request with no answer yet
  for (const [i, entry] of rest.entries()) {
    const ended = () => {
      if (i !== rest.length - 1) throw new Error(`the transcript goes on after ${entry.type}`);
    };
    let action: Lean4Action;
    if (entry.type === "effects/v1:answered" && awaiting) {
      responses.push(entry.response);
      awaiting = false;
      continue;
    } else if (entry.type === "effects/v1:stopped") {
      ended();
      return;
    } else if (entry.type === "effects/v1:requested" && !awaiting) {
      action = { request: [entry.signature, entry.operation, entry.args] };
    } else if (entry.type === "effects/v1:halted" && !awaiting) {
      action = { halt: entry.result };
      ended();
    } else {
      throw new Error(`the transcript has ${entry.type} out of order`);
    }
    if (!(await isNextAction(programs, machine, first.input, responses, action))) {
      throw new Error(`entry ${i + 1} (${entry.type}) isn't the program's next action`);
    }
    awaiting = entry.type === "effects/v1:requested";
  }
  if (awaiting || rest.length === 0) throw new Error("the transcript ends mid-run");
}
