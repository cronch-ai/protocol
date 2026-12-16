import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.js";

const file = path.join(import.meta.dirname, "..", "..", "vectors", "exchange-v1-log.json");
const vectors = JSON.parse(fs.readFileSync(file, "utf8")).vectors;
const hex = (bytes) => Buffer.from(bytes).toString("hex");

// A vector's `hex` is the encoding of an array of byte strings: the entries' encodings.
function entriesOf(text) {
  const b = Buffer.from(text, "hex");
  let at = 0;
  const argument = (major) => {
    const head = b[at++];
    assert.equal(head >> 5, major);
    const info = head & 31;
    if (info < 24) return info;
    const size = 1 << (info - 24);
    const n = b.readUIntBE(at, size);
    at += size;
    return n;
  };
  return Array.from({ length: argument(4) }, () => {
    const n = argument(2);
    at += n;
    return new Uint8Array(b.subarray(at - n, at));
  });
}

function payoutOf(v) {
  return {
    state: v.state,
    ...(v.closed === undefined ? {} : { closed: BigInt(v.closed) }),
    ...(v.payments === undefined
      ? {}
      : {
          payments: v.payments.map((p) => ({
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
      assert.equal(log.reveal, BigInt(v.reveal), v.name);
      assert.equal(log.clock, v.clock, v.name);
      assert.equal(log.items.length, entries.length, v.name);
    } else {
      assert.throws(
        () => cronch.readLog(entries),
        (e) => e.name === "CronchError" && e.log === v.error,
        v.name,
      );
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
  const example = vectors.find((v) => v.name === "the example, for a proof");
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
    items.map((i) => `${i.time} ${i.kind} ${i.party ?? ""}`.trim()),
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
  assert.deepEqual(
    cronch.bountyPayout(log, 1, example.accepted).payments.map((p) => [p.party, p.amount]),
    [
      ["did:web:cy.example", 8n],
      ["did:web:bo.example", 23n],
      ["did:web:di.example", 69n],
    ],
  );
});

// An entry's body: the byte string under `body` in the entry's map.
function bodyOf(entry) {
  const outcome = cronch.entryResult(entry);
  return outcome.body;
}

test("a host appends nothing that a reader would reject", () => {
  const example = vectors.find((v) => v.name === "the example, for a proof");
  const entries = entriesOf(example.hex);
  const last = cronch.readLog(entries).items.at(-1).time;
  // Earlier than the entry before.
  assert.throws(
    () => cronch.appendEntry(entries, last - 1n, bodyOf(entries[2])),
    (e) => e.name === "CronchError" && e.log === "time",
  );
  // A body that is not a call of this log: the log's own terms.
  assert.throws(
    () => cronch.appendEntry(entries, last, bodyOf(entries[0])),
    (e) => e.name === "CronchError" && e.log === "body",
  );
  // A commit is appended, and answered with its entry.
  const entry = cronch.appendEntry(entries, last + 1n, bodyOf(entries[2]));
  const result = cronch.entryResult(entry);
  assert.equal(result.type, "exchange/v1:entry");
  assert.equal(result.time, last + 1n);
});
