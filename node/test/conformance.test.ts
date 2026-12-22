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
import { answer, descriptor, hostLog, maxMessage, newKey, put, serve, wellKnown } from "../node.ts";
import type { Answer, Construction, Node } from "../node.ts";
import { checks, conformance, probe, probeUnit } from "../conformance.ts";

const proof: Construction = {
  type: "construction",
  term: { type: "lean4/source", release: "4.35.0", text: "by decide", links: [] },
};

/**
 * A reference node that answers every goal with `proof`, and keeps it for `fetch`. It hosts a log,
 * answering reads with at most 1,000 bytes of entries: its terms entry (2,070 bytes) alone, then
 * a few commits at a time.
 */
function solver(): Node {
  const node: Node = {
    key: newKey(),
    objects: new Map(),
    solve: () => {
      put(node, proof);
      return proof;
    },
  };
  hostLog(node, 1000);
  return node;
}

/** How a node answers one HTTP request, from its body and its `Content-Type`. */
type Handler = (bytes: Uint8Array, contentType: string | undefined) => Promise<Answer | { status: 415 }>;

/** How a broken node differs from `serve` outside its handler. */
interface Quirks {
  /** The size past which it answers 413, if not the `maxMessage` its descriptor declares. */
  limit?: number;
  /** The keys its descriptor lists, if not its own. */
  keys?: string[];
  /**
   * The extensions its descriptor lists, if not the ones it implements. Without `exchange/v1`, it
   * lists no logs.
   */
  extensions?: string[];
  /** The logs its descriptor lists, if not the one it hosts. */
  logs?: string[];
}

/** `handler` served on 127.0.0.1 for `node`, as `serve` serves a node, but for `quirks`. */
async function serving(node: Node, handler: Handler, { limit = maxMessage, keys, extensions, logs }: Quirks = {}) {
  let described: Uint8Array = new Uint8Array();
  const server = http.createServer(async (request, response) => {
    if (request.method === "GET" && request.url === wellKnown) {
      return response.writeHead(200, { "content-type": "application/cbor" }).end(described);
    }
    const parts: Buffer[] = [];
    let size = 0;
    for await (const part of request) {
      size += part.length;
      if (size > limit) return response.writeHead(413).end();
      parts.push(part);
    }
    const answered = await handler(new Uint8Array(Buffer.concat(parts)), request.headers["content-type"]).catch(
      (e) => (console.error(e), { status: 500 as const }),
    );
    if (answered.status !== 200) return response.writeHead(answered.status).end();
    response.writeHead(200, { "content-type": "application/cbor" }).end(answered.body);
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address() as { port: number };
  const url = `http://127.0.0.1:${port}/`;
  const own = cronch.decodeDescriptor(descriptor(node, url));
  const listed = extensions ?? own.extensions;
  const { logs: _, ...rest } = own;
  described = cronch.encodeDescriptor({
    ...rest,
    keys: keys ?? own.keys,
    extensions: listed,
    ...(listed.includes("exchange/v1") && own.logs ? { logs: logs ?? own.logs } : {}),
  });
  return { url, close: () => server.close() };
}

/** The reference node's handler: `answer`, behind `serve`'s content-type rule. */
const reference =
  (node: Node): Handler =>
  async (bytes, contentType) =>
    contentType === "application/cbor" ? answer(node, bytes) : { status: 415 };

/**
 * A response to `request` with `result`, signed by `node` unless `signed` is false, with
 * `signed/v1` required if `required`.
 */
function respond(
  node: Node,
  request: Envelope,
  result: Outcome,
  { signed = true, hash = cronch.requestHash(request), required = false } = {},
): Answer {
  const response: Envelope = {
    type: "envelope",
    nonce: randomBytes(16),
    payload: { type: "response", request: hash, result },
    ext: {},
    required: [],
  };
  const sent = signed ? cronch.signEnvelope(response, node.key.secret, null, required) : response;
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
/** The read `call` carries, if it is a read that the node would answer. */
const readIn = (call: Envelope) => {
  try {
    return cronch.logReadOf(call);
  } catch {}
};
const logName = (node: Node) => cronch.hashOf(node.log!.entries[0]);
const isSigned = (call: Envelope) => cronch.signedOf(call) !== undefined;
const fetchedHeld = (node: Node, call: Envelope) =>
  call.payload.type === "fetch" && node.objects.has((call.payload as { hash: string }).hash);
/** A plain `fetch` of a hash `node` doesn't hold: no requirements, no padding, no deadline. */
const fetchedUnknown = (node: Node, call: Envelope) =>
  call.payload.type === "fetch" &&
  call.required.length === 0 &&
  !(probe in call.ext) &&
  !("deadline/v1" in call.ext) &&
  !("budget/v1" in call.ext) &&
  !("jobs/v1" in call.ext) &&
  !fetchedHeld(node, call);

/** Each broken node, and the one check it must fail. */
const broken: [string, (node: Node) => Handler, Quirks?][] = [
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
        (c) => payloadType(c).startsWith(`${probe}:`),
        (c) => respond(node, c, failure(), { hash: cronch.contentHash(proof) }),
      ),
  ],
  [
    "a call requiring an extension it doesn't implement",
    // ignores `required`: answers the call as if it understood it
    (node) =>
      except(
        node,
        (c) => c.required.includes(probe),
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
        (c) => payloadType(c) === "goal" && Object.keys(c.ext).length === 0,
        () => ({ status: 400 }),
      ),
  ],
  // its descriptor lists another key
  ["its descriptor", reference, { keys: [newKey().public] }],
  // answers 413 one byte short of the size it declares
  ["a message at its size limit", reference, { limit: maxMessage - 1 }],
  // takes one byte more than it declares
  ["a message over its size limit", reference, { limit: maxMessage + 1 }],
  [
    "a call requiring a deadline",
    // lists deadline/v1, but answers a call requiring it `unsupported`
    (node) =>
      except(
        node,
        (c) => c.required.includes("deadline/v1"),
        (c) => respond(node, c, unsupported("deadline/v1")),
      ),
  ],
  [
    "deadline data that doesn't conform",
    // answers a call whatever its deadline data, as if it had none
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "fetch" && "deadline/v1" in c.ext,
        (c) => respond(node, c, { type: "not_found" }),
      ),
  ],
  [
    "a deadline on a message that isn't a call",
    // discards an unsolicited object that carries a deadline
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "goal" && "deadline/v1" in c.ext,
        () => ({ status: 400 }),
      ),
  ],
  [
    "a call requiring a budget",
    // lists budget/v1, but answers a call requiring it `unsupported`
    (node) =>
      except(
        node,
        (c) => c.required.includes("budget/v1"),
        (c) => respond(node, c, unsupported("budget/v1")),
      ),
  ],
  [
    "a budget requiring a unit it doesn't count",
    // ignores a required unit it doesn't count
    (node) =>
      except(
        node,
        (c) => c.required.includes(probeUnit),
        (c) => respond(node, c, { type: "not_found" }),
      ),
  ],
  [
    "budget data that doesn't conform",
    // answers an unsigned call whatever its budget data, as if it had none
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "fetch" && !isSigned(c) && "budget/v1" in c.ext,
        (c) => respond(node, c, { type: "not_found" }),
      ),
  ],
  [
    "a budget on a message that isn't a call",
    // discards an unsolicited object that carries a budget
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "goal" && "budget/v1" in c.ext,
        () => ({ status: 400 }),
      ),
  ],
  [
    "a poll or a cancel of an unknown job",
    // answers every poll and cancel `running`, whatever the job
    (node) =>
      except(
        node,
        (c) => payloadType(c).startsWith("jobs/v1:") && isSigned(c),
        (c) => respond(node, c, cronch.jobResult({ kind: "running" })),
      ),
  ],
  [
    "a solve that offers jobs",
    // answers with a job, then forgets it
    (node) =>
      except(
        node,
        (c) => payloadType(c).startsWith("jobs/v1:") && isSigned(c),
        (c) => respond(node, c, { type: "failure", reason: "jobs/v1:unknown_job" }),
      ),
  ],
  [
    "jobs data that doesn't conform",
    // answers an unsigned call whatever its jobs data, as if it had none
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "fetch" && !isSigned(c) && "jobs/v1" in c.ext,
        (c) => respond(node, c, { type: "not_found" }),
      ),
  ],
  [
    "jobs data on a message that isn't a call",
    // discards an unsolicited object that carries jobs data
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "goal" && "jobs/v1" in c.ext,
        () => ({ status: 400 }),
      ),
  ],
  [
    "a job call that doesn't conform",
    // answers an unsigned job call without checking it
    (node) =>
      except(
        node,
        (c) => payloadType(c).startsWith("jobs/v1:") && !isSigned(c),
        (c) => respond(node, c, { type: "failure", reason: "jobs/v1:unknown_job" }),
      ),
  ],
  // lists a log it doesn't host
  ["its logs", reference, { logs: [cronch.contentHash(proof)] }],
  [
    "a commit to its log",
    // answers a commit with the entry it would append, but doesn't append it
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "exchange/v1:commit",
        (c) => {
          const { time } = cronch.decodeCbor(node.log!.entries.at(-1)!) as { time: bigint };
          const entry = cronch.appendEntry(node.log!.entries, time, cronch.encodeEnvelope(c));
          return respond(node, c, cronch.entryResult(entry), { required: true });
        },
      ),
  ],
  [
    "a commit to its log",
    // answers a commit with the log's last entry
    (node) =>
      except(
        node,
        (c) => payloadType(c) === "exchange/v1:commit",
        (c) => respond(node, c, cronch.entryResult(node.log!.entries.at(-1)!), { required: true }),
      ),
  ],
  [
    "a read of a log it doesn't host",
    // answers a read of a log it doesn't host with no entries
    (node) =>
      except(
        node,
        (c) => readIn(c) !== undefined && readIn(c)?.log !== logName(node),
        (c) => respond(node, c, cronch.logEntries(readIn(c)!.log, 0n, []), { required: true }),
      ),
  ],
];

function unsupported(namespace: string): Outcome {
  return { type: "failure", reason: "unsupported", detail: cronch.encodeCbor([namespace]) };
}

function failure(): Outcome {
  return unsupported(probe);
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

test("a node that doesn't list an extension skips its checks, and passes the rest", async () => {
  const node = solver();
  const served = await serving(node, reference(node), { extensions: ["signed/v1"] });
  try {
    const found = await conformance({ url: served.url, key: node.key.public });
    assert.deepEqual(failed(found), []);
    assert.deepEqual(
      found.filter((f) => f.skipped !== undefined).map((f) => f.check),
      checks.filter((c) => c.extension !== undefined).map((c) => c.name),
    );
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
  for (const [check, breaking, quirks] of broken) {
    const node = solver();
    const served = await serving(node, breaking(node), quirks);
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
      [0, 1, 2, 3, 4, 7, 8, 10, 13, 14, 17, 18, 22, 23, 24].map((i) => checks[i].name),
    );
    // The node discards a call signed for another key, and signs its answer to an unsigned one with its own.
    for (const f of found.slice(0, 4))
      assert.match(f.failure!, /^no response: HTTP 400: the node discarded the call/);
    assert.equal(found[4].failure, "the response isn't signed by the peer's key");
    assert.equal(found[5].failure, "its descriptor doesn't list the key given");
    assert.match(found[6].failure!, /^no response: HTTP 400/);
    for (const f of found.slice(7)) assert.match(f.failure!, /^no response: HTTP 400: the node discarded the call/);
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
