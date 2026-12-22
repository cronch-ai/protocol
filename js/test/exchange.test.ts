import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.ts";
import { hex, thrown, unhex } from "./cronch.ts";

interface Payment {
  commit: number;
  party: string;
  effort: number;
  amount: number;
}

interface Vector {
  name: string;
  kind: "log" | "payout";
  hex: string;
  valid?: boolean;
  log?: string;
  reveal?: number;
  clock?: string;
  error?: string;
  bounty: number;
  accepted: Record<string, string[]>;
  state: "open" | "expired" | "settled";
  closed?: number;
  payments?: Payment[];
}

const file = path.join(import.meta.dirname, "..", "..", "vectors", "exchange-v1-log.json");
const vectors: Vector[] = JSON.parse(fs.readFileSync(file, "utf8")).vectors;

// A vector's `hex` is the encoding of an array of byte strings: the entries' encodings.
function entriesOf(text: string): Uint8Array[] {
  const entries = cronch.decodeCbor(unhex(text));
  assert.ok(Array.isArray(entries) && entries.every((e) => e instanceof Uint8Array));
  return entries;
}

function payoutOf(v: Vector) {
  return {
    state: v.state,
    ...(v.closed === undefined ? {} : { closed: BigInt(v.closed) }),
    ...(v.payments === undefined
      ? {}
      : {
          payments: v.payments.map((p: Payment) => ({
            commit: p.commit,
            party: p.party,
            effort: BigInt(p.effort),
            amount: BigInt(p.amount),
          })),
        }),
  };
}

test("exchange-v1-log.json: each log is read, or rejected for its reason", () => {
  for (const v of vectors.filter((v) => v.kind === "log")) {
    const entries = v.hex === "" ? [] : entriesOf(v.hex);
    if (v.valid) {
      const log = cronch.readLog(entries);
      assert.equal(log.name, v.log, v.name);
      assert.equal(log.reveal, BigInt(v.reveal!), v.name);
      assert.equal(log.clock, v.clock, v.name);
      assert.equal(log.items.length, entries.length, v.name);
    } else {
      assertLogError(() => cronch.readLog(entries), v.error, v.name);
    }
  }
});

test("exchange-v1-log.json: each payout", () => {
  for (const v of vectors.filter((v) => v.kind === "payout")) {
    const payout = cronch.bountyPayout(entriesOf(v.hex), v.bounty, v.accepted);
    assert.deepEqual(payout, payoutOf(v), v.name);
  }
});

// Section 11.4's example, hosted: the host opens a log with its terms and appends each call it
// receives, at the time it receives it. The entries it writes are the vector's, byte for byte,
// and the payout is 8, 23 and 69.
test("a host that appends the example's calls writes the example's log", () => {
  const example = theExample();
  const want = entriesOf(example.hex);
  const read = cronch.readLog(want);

  const log = [cronch.openLog(read.host, read.reveal, undefined, read.items[0].time)];
  assert.equal(cronch.hashOf(log[0]), read.name);
  for (const [at, item] of read.items.entries()) {
    if (at === 0) continue;
    const body = bodyOf(want[at]);
    const envelope = cronch.decodeEnvelope(body);
    assert.deepEqual(cronch.exchangeCallOf(envelope), {
      kind: item.kind,
      log: read.name,
    });
    log.push(cronch.appendEntry(log, item.time, body));
  }
  assert.deepEqual(log.map(hex), want.map(hex));

  const { items } = cronch.readLog(log);
  assert.deepEqual(
    items.map((i) => `${i.time} ${i.kind} ${"party" in i ? i.party : ""}`.trim()),
    [
      "0 terms",
      "0 bounty",
      "1 commit",
      "1 reveal did:web:cy.example",
      "4 commit",
      "4 reveal did:web:bo.example",
      "10 commit",
      "10 reveal did:web:di.example",
      "21 head",
    ],
  );
  const payout = cronch.bountyPayout(log, 1, example.accepted);
  assert.equal(payout?.state, "settled");
  assert.deepEqual(
    payout.payments.map((p) => [p.party, p.amount]),
    [
      ["did:web:cy.example", 8n],
      ["did:web:bo.example", 23n],
      ["did:web:di.example", 69n],
    ],
  );
});

// An entry's body: the byte string under `body` in the entry's map.
function bodyOf(entry: Uint8Array): Uint8Array {
  const { body } = cronch.decodeCbor(entry) as { body: Uint8Array };
  return body;
}

function theExample(): Vector {
  const example = vectors.find((v) => v.name === "the example, for a proof");
  assert.ok(example);
  return example;
}

/** Asserts that `f` throws a `CronchError` whose `log` field is `reason`. */
function assertLogError(f: () => unknown, reason: string | undefined, message?: string) {
  const e = thrown(f);
  assert.equal(e.name, "CronchError", message);
  assert.equal((e as { log?: string }).log, reason, message);
}

test("a host appends nothing that a reader would reject", () => {
  const entries = entriesOf(theExample().hex);
  const last = cronch.readLog(entries).items.at(-1)!.time;
  // Earlier than the entry before.
  assertLogError(() => cronch.appendEntry(entries, last - 1n, bodyOf(entries[2])), "time");
  // A body that is not a call of this log: the log's own terms.
  assertLogError(() => cronch.appendEntry(entries, last, bodyOf(entries[0])), "body");
  // A commit is appended, and answered with its entry.
  const entry = cronch.appendEntry(entries, last + 1n, bodyOf(entries[2]));
  const result = cronch.entryResult(entry);
  assert.equal(result.type, "exchange/v1:entry");
  assert.equal((result as { time?: bigint }).time, last + 1n);
});

// Section 9.4's reads, as `exchange-v1.json` gives them: a read (`request`), its response (`hex`),
// and the log's host. A reader accepts the valid ones' entries, and discards the others.
test("exchange-v1.json: a reader accepts a read's entries, or discards them", () => {
  const reads = cronch.vectors("exchange-v1.json").filter((v) => v.host !== undefined);
  assert.equal(reads.length, 10);
  for (const v of reads) {
    const request = cronch.decodeEnvelope(unhex(v.request));
    const response = cronch.decodeEnvelope(unhex(v.hex));
    if (v.valid) {
      const read = cronch.logReadOf(request)!;
      const accepted = cronch.acceptLogEntries(request, response, v.host)!;
      assert.equal(accepted.log, read.log, v.name);
      assert.equal(accepted.from, read.from, v.name);
      const result = cronch.unchecked(response.payload).result as { entries: Uint8Array[] };
      assert.deepEqual(accepted.entries.map(hex), result.entries.map(hex), v.name);
    } else {
      assert.equal(thrown(() => cronch.acceptLogEntries(request, response, v.host)).name, "CronchError", v.name);
    }
  }
});

// A host's side of a read, through the package: the call, the read it carries, and the result.
test("a read and its entries, built and read back", () => {
  const entries = entriesOf(theExample().hex);
  const log = cronch.hashOf(entries[0]);
  const read = cronch.logRead(log, 2n);
  const envelope = { type: "envelope", nonce: new Uint8Array(16), payload: read, ext: {}, required: [] } as const;
  assert.deepEqual(cronch.logReadOf(cronch.unchecked(envelope)), { log, from: 2n });
  assert.equal(cronch.exchangeCallOf(cronch.unchecked(envelope)), undefined);
  const result = cronch.logEntries(log, 2n, entries.slice(2, 5));
  assert.equal(result.type, "exchange/v1:entries");
  // A commit's call, which a host appends.
  const commit = cronch.logCommit(log, cronch.hashOf(new Uint8Array(1)));
  assert.deepEqual(cronch.exchangeCallOf(cronch.unchecked({ ...envelope, payload: commit })), { kind: "commit", log });
});
