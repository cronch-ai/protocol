// A minimal reference node: the core's two calls, `solve` and `fetch` (spec/core.md, Section 6),
// over the HTTP transport (spec/transports/http.md, Section 3), with `signed/v1` signatures. It
// uses only the `cronch-protocol` package: every encoding, hash and signature is the package's.

import fs from "node:fs";
import http from "node:http";
import { randomBytes } from "node:crypto";
import * as cronch from "cronch-protocol";
import type { Call, CronchObject, Envelope, Hash, Outcome, SecretKeyData } from "cronch-protocol";

cronch.initSync({
  module: fs.readFileSync(new URL(import.meta.resolve("cronch-protocol/cronch_protocol.wasm"))),
});

/** The extensions this node implements (core.md, Section 5.2). */
export const implemented = ["signed/v1"];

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

/** What a node answers with, and what it serves to `fetch`. */
export interface Node {
  /** Signs every response, for the caller's key if the call was signed. */
  key: Key;
  /** The objects `fetch` serves, by content hash. */
  objects: Map<Hash, CronchObject>;
  /** A construction for `goal`, or `undefined` for none (answered `unsolved`). */
  solve: (goal: Goal) => Construction | undefined | Promise<Construction | undefined>;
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

/** The result of a call whose requirements this node understands (core.md, Sections 6.1, 6.2 and 6.5). */
async function resultOf(node: Node, call: Call): Promise<Outcome> {
  if (call.type === "solve") {
    return (await node.solve(call.goal)) ?? failure("unsolved");
  }
  if (call.type === "fetch") {
    return node.objects.get(call.hash) ?? { type: "not_found" };
  }
  // An extension call: this node implements no extension that defines calls.
  const namespace = call.type.slice(0, call.type.indexOf(":"));
  return failure("unsupported", cronch.encodeCbor([namespace]));
}

/** How `node` answers the bytes of one message: core.md, Section 8, in order. */
export async function answer(node: Node, bytes: Uint8Array): Promise<Answer> {
  let envelope: Envelope;
  let signer: string | undefined;
  try {
    envelope = cronch.decodeEnvelope(bytes);
    cronch.checkExtensions(envelope);
    signer = cronch.verifyEnvelope(envelope, [node.key.public]);
  } catch {
    return { status: 400 };
  }
  const unsupported = cronch.unsupportedRequirements(envelope, implemented, []);
  const payload = envelope.payload;
  if (!isCall(payload)) return { status: unsupported ? 400 : 202 };
  const response: Envelope = {
    type: "envelope",
    nonce: randomBytes(16),
    payload: {
      type: "response",
      request: cronch.requestHash(envelope),
      result: unsupported ?? (await resultOf(node, payload)),
    },
    ext: {},
    required: [],
  };
  const signed = cronch.signEnvelope(response, node.key.secret, signer ?? null, false);
  return { status: 200, body: cronch.encodeEnvelope(signed) };
}

/** The most bytes a message may have: larger ones are answered `413 Content Too Large`. */
export const maxMessage = 16 * 1024 * 1024;

/** Serves `node` at `http://<host>:<port>/` until `close` is called. Port 0 picks a free one. */
export function serve(
  node: Node,
  port = 0,
  host = "127.0.0.1",
): Promise<{ url: string; close: () => void }> {
  const server = http.createServer(async (request, response) => {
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
      resolve({ url: `http://${host}:${bound}/`, close: () => server.close() });
    });
  });
}

/** Another node: where it receives messages, and the key it must sign its responses with. */
export interface Peer {
  url: string;
  key: string;
}

/** Whether `result` is permitted for `call` (core.md, Sections 6.3 and 6.5). */
function permitted(call: Call, result: Outcome): boolean {
  if (result.type === "failure") return true;
  if (call.type === "solve") return result.type === "construction";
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
 * requester checks it, or counts a check run of it (core.md, Section 6.3).
 */
export async function call(key: Key, peer: Peer, payload: Call): Promise<Outcome> {
  const request = cronch.signEnvelope(
    { type: "envelope", nonce: randomBytes(16), payload, ext: {}, required: [] },
    key.secret,
    peer.key,
    false,
  );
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
  if (!permitted(payload, result)) throw new Error(`a ${payload.type} doesn't permit the result ${result.type}`);
  cronch.notUnderstood(result); // throws if an `unsupported` failure's detail isn't a list of requirements
  if (payload.type === "fetch" && result.type !== "failure" && result.type !== "not_found") {
    if (cronch.contentHash(result as CronchObject) !== payload.hash) {
      throw new Error("the fetched object isn't the one asked for");
    }
  }
  return result;
}
