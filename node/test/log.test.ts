// A reference node that hosts an `exchange/v1` log (spec/exchange-v1.md, Section 9): it lists the
// log in its descriptor, appends the calls that name it, and answers reads a page at a time
// (Section 9.4). Run with `npm test` in node/.

import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { test } from "node:test";
import * as cronch from "cronch-protocol";
import type { Call, Envelope, Hash, Outcome } from "cronch-protocol";
import { call, fetchLog, hostLog, newKey, send, serve, wellKnown } from "../node.ts";
import type { Key, Node, Peer } from "../node.ts";

/** A node that solves nothing and hosts a log, answering reads with at most `page` bytes. */
function host(page?: number): { node: Node; log: Hash } {
  const node: Node = { key: newKey(), objects: new Map(), solve: () => undefined };
  return { node, log: hostLog(node, page) };
}

async function started(node: Node) {
  const served = await serve(node);
  return { peer: { url: served.url, key: node.key.public }, close: served.close };
}

const envelope = (payload: Envelope["payload"]): Envelope => ({
  type: "envelope",
  nonce: randomBytes(16),
  payload,
  ext: {},
  required: [],
});

const signed = (key: Key, peer: Peer, payload: Call) => cronch.signEnvelope(envelope(payload), key.secret, peer.key, false);

/** A commit to a fresh digest on `log`. */
const commit = (log: Hash) => cronch.logCommit(log, cronch.hashOf(randomBytes(32)));

/** How many entries each read from 0 got, ending with the empty one: the pages, read by hand. */
async function pages(key: Key, peer: Peer, log: Hash): Promise<number[]> {
  const sizes: number[] = [];
  let from = 0n;
  for (;;) {
    const request = signed(key, peer, cronch.logRead(log, from));
    const page = cronch.acceptLogEntries(request, await send(key, peer, request), peer.key)!;
    sizes.push(page.entries.length);
    if (page.entries.length === 0) return sizes;
    from += BigInt(page.entries.length);
  }
}

test("B lists its log in its descriptor, with exchange/v1", async () => {
  const { node, log } = host();
  const b = await started(node);
  try {
    const d = cronch.decodeDescriptor(new Uint8Array(await (await fetch(new URL(wellKnown, b.peer.url))).arrayBuffer()));
    assert.deepEqual(d.logs, [log]);
    assert.deepEqual(d.extensions, ["budget/v1", "deadline/v1", "exchange/v1", "jobs/v1", "signed/v1"]);
  } finally {
    b.close();
  }
});

test("B appends 3 commits, each answered with its entry, and A reads back the 4 entries", async () => {
  const a = newKey();
  const { node, log } = host();
  const b = await started(node);
  try {
    for (let i = 0; i < 3; i++) {
      const request = signed(a, b.peer, commit(log));
      const response = await send(a, b.peer, request);
      const result = (response.payload as { result: Outcome }).result;
      assert.equal(result.type, "exchange/v1:entry");
      assert.deepEqual(response.required, ["signed/v1"]);
    }
    const entries = await fetchLog(a, b.peer, log);
    assert.equal(entries.length, 4);
    const read = cronch.readLog(entries);
    assert.equal(read.name, log);
    assert.equal(read.host, node.key.public);
    assert.deepEqual(read.items.map((i) => i.kind), ["terms", "commit", "commit", "commit"]);
  } finally {
    b.close();
  }
});

// The same log of a terms entry and 5 commits, read under four page sizes. The terms entry is
// 2,070 bytes (the host's key holds an ML-DSA-65 key of 1,952), and each unsigned commit's 264:
//
//   page        reads get              why
//   1           1 1 1 1 1 1 0          over budget at once, but each read sends at least one
//   600         1 2 2 1 0              2,070 alone; 264 + 264 = 528 fits, a third (792) doesn't
//   2,400       2 4 0                  2,070 + 264 = 2,334 fits; the other four are 1,056
//   1 MiB       6 0                    everything
test("B pages its entries by its byte budget, and always sends at least one", async () => {
  const a = newKey();
  for (const [page, want] of [
    [1, [1, 1, 1, 1, 1, 1, 0]],
    [600, [1, 2, 2, 1, 0]],
    [2400, [2, 4, 0]],
    [1 << 20, [6, 0]],
  ] as const) {
    const { node, log } = host(page);
    const b = await started(node);
    try {
      for (let i = 0; i < 5; i++) await send(a, b.peer, envelope(commit(log)));
      const sizes = node.log!.entries.map((e) => e.length);
      assert.deepEqual(sizes, [2070, 264, 264, 264, 264, 264]);
      assert.deepEqual(await pages(a, b.peer, log), want, `page of ${page} bytes`);
      assert.equal((await fetchLog(a, b.peer, log)).length, 6);
    } finally {
      b.close();
    }
  }
});

test("B refuses a read of a log it doesn't host and a commit to one, and reads past the end empty", async () => {
  const a = newKey();
  const { node, log } = host();
  const other = host().log;
  const b = await started(node);
  try {
    const refused = { type: "failure", reason: "refused" };
    assert.deepEqual(await call(a, b.peer, cronch.logRead(other, 0n)), refused);
    assert.deepEqual(await call(a, b.peer, commit(other)), refused);
    // A read past the end is answered with no entries.
    const past = await call(a, b.peer, cronch.logRead(log, 7n));
    assert.deepEqual(past, cronch.logEntries(log, 7n, []));
  } finally {
    b.close();
  }
});

test("B without a log answers a read `unsupported`, naming exchange/v1", async () => {
  const node: Node = { key: newKey(), objects: new Map(), solve: () => undefined };
  const b = await started(node);
  try {
    const result = await call(newKey(), b.peer, cronch.logRead(host().log, 0n));
    assert.deepEqual(cronch.notUnderstood(result), ["exchange/v1"]);
  } finally {
    b.close();
  }
});
