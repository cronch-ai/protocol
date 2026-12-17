import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import * as cronch from "./cronch.js";

const vectors = JSON.parse(
  fs.readFileSync(path.join(import.meta.dirname, "..", "..", "vectors", "execution-v1.json"), "utf8"),
).vectors;
const unhex = (s) => new Uint8Array(Buffer.from(s, "hex"));
const bytes = (n, from = 0) => new Uint8Array(n).map((_, i) => from + i);
const utf8 = (s) => new TextEncoder().encode(s);

function rejected(f) {
  assert.throws(f, (error) => error instanceof Error && error.name === "CronchError");
}

test("execution/v1 message vectors decode and validate", () => {
  for (const vector of vectors.filter((v) => v.kind === "message")) {
    const envelope = cronch.decodeEnvelope(unhex(vector.hex));
    if (!vector.valid) {
      rejected(() => cronch.checkExtensions(envelope));
      continue;
    }
    cronch.checkExtensions(envelope);
    cronch.executionCheck(envelope);
    if (vector.request_hash !== undefined) {
      assert.equal(cronch.requestHash(envelope), vector.request_hash, vector.name);
    }
    if (vector.receiver !== undefined) {
      assert.ok(cronch.verifyEnvelope(envelope, [vector.receiver]), vector.name);
    }
    const result = envelope.payload.type === "response" ? envelope.payload.result : undefined;
    if (result?.type === "execution/v1:receipt") {
      assert.equal(cronch.executionVerifyReceipt(result), true, vector.name);
      const receipt = cronch.executionReceiptOf(result);
      assert.equal(cronch.parseHash(receipt.request).length, 32, vector.name);
      assert.ok(receipt.executor.length > 0, vector.name);
    }
  }
});

test("execution/v1 exchange vectors accept only matching signed receipts", () => {
  for (const vector of vectors.filter((v) => v.kind === "exchange")) {
    const request = cronch.decodeEnvelope(unhex(vector.request));
    const response = cronch.decodeEnvelope(unhex(vector.hex));
    if (!vector.valid) {
      rejected(() => cronch.executionAccept(request, response, vector.earlier ?? []));
      continue;
    }
    const accepted = cronch.executionAccept(request, response, vector.earlier ?? []);
    if (accepted !== undefined) {
      assert.equal(cronch.executionVerifyReceipt(accepted), true, vector.name);
    } else {
      assert.equal(response.payload.result.type, "failure", vector.name);
    }
  }
});

test("a perform is constructed, signed for its executor, and decoded as opaque bytes", () => {
  const requester = { Ed25519: bytes(32, 1) };
  const executor = { Ed25519: bytes(32, 2) };
  const executorKey = cronch.publicKey(executor);
  const effectSignature = cronch.hashOf(utf8("example effect signature"));
  const perform = {
    effectSignature,
    operation: "example/send",
    args: utf8("opaque arguments"),
    capability: utf8("opaque capability"),
    idempotencyKey: bytes(16, 50),
  };
  const envelope = cronch.executionPerformEnvelope(
    perform.effectSignature,
    perform.operation,
    perform.args,
    perform.capability,
    perform.idempotencyKey,
    bytes(16),
    requester,
    executorKey,
  );
  assert.deepEqual(cronch.executionPerformOf(envelope), perform);
  assert.equal(cronch.verifyEnvelope(envelope, [executorKey]), cronch.publicKey(requester));
  assert.deepEqual(envelope.required, ["signed/v1"]);
  rejected(() => cronch.executionPerformOf({ ...envelope, required: [] }));
  assert.throws(
    () => cronch.executionPerformEnvelope(
      effectSignature,
      "example/send",
      perform.args,
      perform.capability,
      bytes(15),
      bytes(16),
      requester,
      executorKey,
    ),
    TypeError,
  );
});

test("receipts are signed, parsed, and accepted against their request hash", () => {
  const requester = { Ed25519: bytes(32, 1) };
  const executor = { Ed25519: bytes(32, 2) };
  const executorKey = cronch.publicKey(executor);
  const request = cronch.executionPerformEnvelope(
    cronch.hashOf(utf8("effect")),
    "example/send",
    utf8("args"),
    utf8("capability"),
    bytes(16, 40),
    bytes(16),
    requester,
    executorKey,
  );
  const requestHash = cronch.requestHash(request);
  const responseBytes = utf8("sent: message 1234");
  const result = cronch.executionSignReceipt(requestHash, responseBytes, 1234n, executor, undefined, []);
  assert.equal(cronch.executionVerifyReceipt(result), true);
  const details = cronch.executionReceiptOf(result);
  assert.equal(details.request, requestHash);
  assert.deepEqual(details.response, responseBytes);
  assert.equal(details.executor, executorKey);
  assert.equal(details.performedAtMs, 1234n);

  const response = {
    type: "envelope",
    nonce: bytes(16, 20),
    payload: { type: "response", request: requestHash, result },
    ext: {},
    required: [],
  };
  const accepted = cronch.executionAccept(request, response, []);
  assert.equal(cronch.executionVerifyReceipt(accepted), true);

  const unsignedRequest = { ...request, required: [] };
  const unsignedRequestHash = cronch.requestHash(unsignedRequest);
  const unsignedReceipt = cronch.executionSignReceipt(
    unsignedRequestHash,
    responseBytes,
    1234n,
    executor,
    undefined,
    [],
  );
  const unsignedResponse = {
    ...response,
    payload: { ...response.payload, request: unsignedRequestHash, result: unsignedReceipt },
  };
  rejected(() => cronch.executionAccept(unsignedRequest, unsignedResponse, []));

  const tampered = {
    ...response,
    payload: {
      ...response.payload,
      result: { ...result, response: utf8("changed") },
    },
  };
  rejected(() => cronch.executionAccept(request, tampered, []));
});

test("a parent receipt verifies every subcontract and refuses an invalid one", () => {
  const childSecret = { Ed25519: bytes(32, 3) };
  const parentSecret = { Ed25519: bytes(32, 4) };
  const child = cronch.executionSignReceipt(
    cronch.hashOf(utf8("child request")),
    utf8("child response"),
    100n,
    childSecret,
    undefined,
    [],
  );
  const parent = cronch.executionSignReceipt(
    cronch.hashOf(utf8("parent request")),
    utf8("parent response"),
    200n,
    parentSecret,
    undefined,
    [child],
  );
  assert.equal(cronch.executionVerifyReceipt(parent), true);
  assert.equal(cronch.executionReceiptOf(parent).subcontracts.length, 1);

  const alteredChild = { ...child, response: utf8("altered") };
  assert.throws(
    () => cronch.executionSignReceipt(
      cronch.hashOf(utf8("another parent")),
      utf8("response"),
      300n,
      parentSecret,
      undefined,
      [alteredChild],
    ),
    TypeError,
  );
});
