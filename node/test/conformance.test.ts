// The conformance suite against the reference node, which passes every check, and against nodes
// broken one way each, which must fail exactly the check aimed at that way. Run with `npm test` in
// node/.

import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import http from "node:http";
import { randomBytes } from "node:crypto";
import { test } from "node:test";
import { promisify } from "node:util";
import * as cronch from "cronch-protocol";
import type { Envelope, Outcome } from "cronch-protocol";
import { answer, newKey, put, serve } from "../node.ts";
import type { Answer, Construction, Node } from "../node.ts";
import { checks, conformance, probe } from "../conformance.ts";

const proof: Construction = {
  type: "construction",
  term: { type: "lean4/source", release: "4.35.0", text: "by decide", links: [] },
};

/** A reference node that answers every goal with `proof`, and keeps it for `fetch`. */
function solver(): Node {
  const node: Node = {
    key: newKey(),
    objects: new Map(),
    solve: () => {
      put(node, proof);
      return proof;
    },
  };
  return node;
}

/** How a node answers one HTTP request, from its body and its `Content-Type`. */
type Handler = (bytes: Uint8Array, contentType: string | undefined) => Promise<Answer | { status: 415 }>;

/** `handler` served on 127.0.0.1, as `serve` serves a node. */
async function serving(handler: Handler) {
  const server = http.createServer(async (request, response) => {
    const parts: Buffer[] = [];
    for await (const part of request) parts.push(part);
    const answered = await handler(new Uint8Array(Buffer.concat(parts)), request.headers["content-type"]);
    if (answered.status !== 200) return response.writeHead(answered.status).end();
    response.writeHead(200, { "content-type": "application/cbor" }).end(answered.body);
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address() as { port: number };
  return { url: `http://127.0.0.1:${port}/`, close: () => server.close() };
}

/** The reference node's handler: `answer`, behind `serve`'s content-type rule. */
const reference =
  (node: Node): Handler =>
  async (bytes, contentType) =>
    contentType === "application/cbor" ? answer(node, bytes) : { status: 415 };

/** A response to `request` with `result`, signed by `node` unless `signed` is false. */
function respond(
  node: Node,
  request: Envelope,
  result: Outcome,
  { signed = true, hash = cronch.requestHash(request) } = {},
): Answer {
  const response: Envelope = {
    type: "envelope",
    nonce: randomBytes(16),
    payload: { type: "response", request: hash, result },
    ext: {},
    required: [],
  };
  const sent = signed ? cronch.signEnvelope(response, node.key.secret, null, false) : response;
  return { status: 200, body: cronch.encodeEnvelope(sent) };
}

/**
 * The reference node, except that for a call `when` picks it answers what `instead` returns. The
 * call is decoded, but not checked: the reference node checks it when it answers.
 */
function except(
  node: Node,
  when: (call: Envelope) => boolean,
  instead: (call: Envelope) => Answer | Promise<Answer>,
): Handler {
  return async (bytes, contentType) => {
    let call: Envelope | undefined;
    try {
      call = cronch.decodeEnvelope(bytes);
    } catch {}
    return call && when(call) ? instead(call) : reference(node)(bytes, contentType);
  };
}

const payloadType = (call: Envelope) => call.payload.type;
const isSigned = (call: Envelope) => cronch.signedOf(call) !== undefined;
const fetchedHeld = (node: Node, call: Envelope) =>
  call.payload.type === "fetch" && node.objects.has((call.payload as { hash: string }).hash);
/** A plain `fetch` of a hash `node` doesn't hold, with no requirements. */
const fetchedUnknown = (node: Node, call: Envelope) =>
  call.payload.type === "fetch" && call.required.length === 0 && !fetchedHeld(node, call);

/** Each broken node, and the one check it must fail. */
const broken: [string, (node: Node) => Handler][] = [
  [
    "fetch of an unknown hash",
    // answers `not_found` unsigned
    (node) =>
      except(
        node,
        (c) => fetchedUnknown(node, c),
        (c) => respond(node, c, { type: "not_found" }, { signed: false }),
      ),
  ],
  [
    "fetch of an unknown hash",
    // answers a hash it doesn't hold with an object it does
    (node) =>
      except(
        node,
        (c) => fetchedUnknown(node, c),
        (c) => respond(node, c, proof),
      ),
  ],
  [
    "solve, then fetch the construction",
    // answers `solve` with a construction it doesn't keep
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "fetch" && fetchedHeld(node, c),
        (c) => respond(node, c, { type: "not_found" }),
      ),
  ],
  [
    "an extension call it doesn't implement",
    // answers an extension call with the wrong request hash
    (node) =>
      except(
        node,
        (c) => payloadType(c).includes(":"),
        (c) => respond(node, c, failure(), { hash: cronch.contentHash(proof) }),
      ),
  ],
  [
    "a call requiring an extension it doesn't implement",
    // ignores `required`: answers the call as if it understood it
    (node) =>
      except(
        node,
        (c) => c.required.length > 0,
        (c) =>
          respond(node, c, node.objects.get((c.payload as { hash: string }).hash) ?? { type: "not_found" }),
      ),
  ],
  [
    "an unsigned call",
    // answers an unsigned call unsigned
    (node) =>
      except(
        node,
        (c) => !isSigned(c) && payloadType(c) === "solve",
        (c) => respond(node, c, proof, { signed: false }),
      ),
  ],
  [
    "a message that doesn't conform",
    // answers what it can't decode 202, as if it were an object
    (node) => async (bytes, contentType) => {
      try {
        cronch.decodeEnvelope(bytes);
      } catch {
        return { status: 202 };
      }
      return reference(node)(bytes, contentType);
    },
  ],
  [
    "a message that isn't a call",
    // answers an unsolicited object 400
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "goal",
        () => ({ status: 400 }),
      ),
  ],
];

function failure(): Outcome {
  return { type: "failure", reason: "unsupported", detail: cronch.encodeCbor([probe]) };
}

const failed = (found: { check: string; failure?: string }[]) => found.filter((f) => f.failure !== undefined);

test("the reference node passes every check", async () => {
  const node = solver();
  const served = await serve(node);
  try {
    const found = await conformance({ url: served.url, key: node.key.public });
    assert.deepEqual(
      found.map((f) => f.check),
      checks.map((c) => c.name),
    );
    assert.deepEqual(failed(found), []);
  } finally {
    served.close();
  }
});

test("a reference node that solves nothing passes every check too", async () => {
  const node: Node = { key: newKey(), objects: new Map(), solve: () => undefined };
  const served = await serve(node);
  try {
    assert.deepEqual(failed(await conformance({ url: served.url, key: node.key.public })), []);
  } finally {
    served.close();
  }
});

test("each broken node fails exactly the check aimed at it", async () => {
  // Every check has a broken node aimed at it.
  assert.deepEqual(
    [...new Set(broken.map(([check]) => check))],
    checks.map((c) => c.name),
  );
  for (const [check, breaking] of broken) {
    const node = solver();
    const served = await serving(breaking(node));
    try {
      const found = failed(await conformance({ url: served.url, key: node.key.public }));
      assert.deepEqual(
        found.map((f) => f.check),
        [check],
        JSON.stringify(found),
      );
    } finally {
      served.close();
    }
  }
});

test("the wrong key fails every check that reads a response", async () => {
  const node = solver();
  const served = await serve(node);
  try {
    const found = failed(await conformance({ url: served.url, key: newKey().public }));
    assert.deepEqual(
      found.map((f) => f.check),
      checks.slice(0, 5).map((c) => c.name),
    );
    // The node discards a call signed for another key, and signs its answer to an unsigned one with its own.
    for (const f of found.slice(0, 4))
      assert.match(f.failure!, /^no response: HTTP 400: the node discarded the call/);
    assert.equal(found[4].failure, "the response isn't signed by the peer's key");
  } finally {
    served.close();
  }
});

test("cronch-conformance prints one line per check and exits 0 for the reference node, 1 for a broken one", async () => {
  const run = (url: string, key: string) =>
    promisify(execFile)(process.execPath, [
      new URL("../cronch-conformance.ts", import.meta.url).pathname,
      url,
      "--key",
      key,
    ]);
  const node = solver();
  const served = await serve(node);
  try {
    const { stdout } = await run(served.url, node.key.public);
    assert.equal(stdout, checks.map((c) => `ok    ${c.name}\n`).join(""));
    await assert.rejects(run(served.url, newKey().public), (e: { code: number; stdout: string }) => {
      assert.equal(e.code, 1);
      assert.match(
        e.stdout,
        /^FAIL  fetch of an unknown hash: no response: HTTP 400: the node discarded the call/m,
      );
      return true;
    });
  } finally {
    served.close();
  }
});
