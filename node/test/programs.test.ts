// The node as a runner of lean4 programs (lean4.md, Section 10): it runs the HTTP getter of
// vectors/lean4/Programs.lean by step goals, and replays transcripts of it. The checker is Lean
// 4.35.0's verdicts as vectors/lean4.json records them, for each step's goal and construction; a
// step with no recorded verdict fails the test, so nothing here passes for want of a checker.

import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";
import * as cronch from "cronch-protocol";
import type { CborValue, EffectsEntryData, Lean4Action } from "cronch-protocol";
import { execute, replay } from "../node.ts";
import type { Construction, Goal, Programs } from "../node.ts";

const file = JSON.parse(fs.readFileSync(new URL("../../vectors/lean4.json", import.meta.url), "utf8"));
const unhex = (h: string) => new Uint8Array(Buffer.from(h, "hex"));
const object = (h: string) => cronch.decodeObject(unhex(h));
const data = (h: string) => cronch.decodeCbor(unhex(h));
const composition = (name: string) => file.compositions.find((c: { name: string }) => c.name === name);
const encoded = (o: unknown) => Buffer.from(cronch.encodeObject(o as Construction)).toString("hex");

/** Lean's verdicts, by goal and construction, from every composition of lean4.json that has one. */
const verdicts = new Map<string, boolean>(
  file.compositions.filter((c: { accepted?: boolean }) => c.accepted !== undefined).map(
    (c: { goal: string; construction: string; accepted: boolean }) => [`${c.goal} ${c.construction}`, c.accepted],
  ),
);
const checked: string[] = [];
const programs: Programs = {
  library: { language: file.languages["4.35.0"], refs: file.programs.library },
  check: async (construction, goal) => {
    const verdict = verdicts.get(`${encoded(goal)} ${encoded(construction)}`);
    if (verdict === undefined) throw new Error("no verdict of Lean's for this step");
    checked.push(encoded(goal));
    return verdict;
  },
};

const getter = composition("the HTTP getter against its program goal");
const program = object(getter.construction) as Construction;
const goal = object(getter.goal) as Goal;
const step = (name: string) => file.programs.steps.find((s: { name: string }) => s.name === name);
const first = step("the getter's first action: GET the url");
const second = step("the getter's second action: halt with the response");
const input = data(first.input); // "https://example.com/"
const get = data(first.action.request[2]); // {uri: input, fields: []}
const tracker = data(step("not the getter's first action: GET the tracker").action.request[2]);
const page = data(second.responses[0]); // {status: 200, fields: [], content: h'6869'}
const http = first.action.request[0];

/** An evaluator that proposes `actions` in turn, whatever the machine is. */
const proposing = (...actions: Lean4Action[]) => async () => actions.shift()!;
const getAction: Lean4Action = { request: [http, "get", get] };

test("runs the getter: each action is confirmed by its step goal before it's taken", async () => {
  checked.length = 0;
  const performed: CborValue[] = [];
  const entries = await execute(programs, program, goal, input, proposing(getAction, { halt: page }), async (s, o, args) => {
    performed.push(args);
    return page;
  });
  assert.deepEqual(entries, [
    { type: "effects/v1:requested", signature: http, operation: "get", args: get },
    { type: "effects/v1:answered", response: page },
    { type: "effects/v1:halted", result: page },
  ]);
  assert.deepEqual(performed, [get]);
  assert.deepEqual(checked, [first.goal, second.goal]);
});

test("refuses an evaluator's action that isn't the getter's, before performing it", async () => {
  const entries = await execute(
    programs, program, goal, input,
    proposing({ request: [http, "get", tracker] }),
    async () => assert.fail("performed a request the program doesn't make"),
  );
  assert.deepEqual(entries, [{ type: "effects/v1:stopped", reason: { reason: "refused" } }]);
});

const started: EffectsEntryData = { type: "effects/v1:started", run: http, program: http, input };

test("replays an honest transcript of the getter", async () => {
  checked.length = 0;
  await replay(programs, program, [
    started,
    { type: "effects/v1:requested", signature: http, operation: "get", args: get },
    { type: "effects/v1:answered", response: page },
    { type: "effects/v1:halted", result: page },
  ]);
  assert.deepEqual(checked, [first.goal, second.goal]);
});

test("a transcript in which the getter GETs the tracker doesn't replay", async () => {
  // Every check of checkTranscript passes for it: `get` of `http` is in the goal's uses.
  await assert.rejects(
    replay(programs, program, [
      started,
      { type: "effects/v1:requested", signature: http, operation: "get", args: tracker },
      { type: "effects/v1:answered", response: page },
      { type: "effects/v1:halted", result: page },
    ]),
    /entry 1 \(effects\/v1:requested\) isn't the program's next action/,
  );
});

test("a transcript that stops replays if the entries before it do", async () => {
  await replay(programs, program, [
    started,
    { type: "effects/v1:requested", signature: http, operation: "get", args: get },
    { type: "effects/v1:stopped", reason: { reason: "refused" } },
  ]);
});

test("a program that isn't Subtype.mk of a machine and a proof isn't run", async () => {
  const theorem = object(composition("the tracker has no proof: the theorem tracker_fails of Programs.lean").construction);
  await assert.rejects(replay(programs, theorem as Construction, [started]), { name: "CronchError" });
});
