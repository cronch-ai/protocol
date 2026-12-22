# A minimal reference node

A Cronch node in TypeScript, built only on the `cronch-protocol` package in `../js`: every
encoding, content hash and signature is the package's, so this directory has no CBOR or crypto of
its own. It answers the core's two calls over the HTTP transport, signed with `signed/v1`:

- `solve`: with whatever construction or failure its `solve` function returns, else `unsolved`.
  The function gets the call's verified signer, or `undefined` for an unsigned call, so a node can
  refuse unsigned solves by returning `signatureRequired` (`signed/v1:required`).
- `fetch`: with an object it holds, else `not_found`.
- any extension call: `unsupported`, naming the extension.

It implements `deadline/v1`: a call whose deadline elapses before its result is ready is answered
`deadline/v1:expired` then. It implements `budget/v1`, and counts `budget/v1:calls` exactly: it
sends no calls of its own, so it consumes none. A call requiring any other unit is `unsupported`.
It implements `jobs/v1`: a `solve` that offers jobs is answered at once with a job, whose `poll`
gives its status and, once solved, its head, which `fetch` serves. It answers `poll` and `cancel`
only to the key that signed the `solve`; to any other the job is unknown. A job cancelled before
its result is done with the failure `unsolved`.

A node that calls `hostLog` hosts an `exchange/v1` log (`spec/exchange-v1.md`, Section 9), opened
with its key as host: its descriptor then lists `exchange/v1` and the log's name under `logs`. It
appends each offer of a bounty, commit, reveal and head that names the log, and answers it with
the entry, signed with `signed/v1` required. It answers `exchange/v1:read` (Section 9.4) with the
entries from `from` that fit in its page (64 KiB unless `hostLog` is given another), but always at
least one while there are any. It refuses (`refused`) a read or a call of a log it doesn't host,
a call it can't append because a reader would then reject the log, and every other
`exchange/v1` call.

As a requester, `call` signs a call for a peer, sends it, and throws unless the response is signed
by the peer's key, answers that call, has a result the call permits, and, for `fetch`, hashes to
the hash asked for. It does not check a construction against its goal: that is the requester's
next step (`spec/core.md`, Section 6.3).

As a reader, `fetchLog` reads a peer's log from 0, a page at a time, until a read gets no
entries, discards any page that isn't signed by the peer or doesn't answer its read, and throws
unless the entries are a log that a reader accepts, hosted by the peer (Section 9.2).

As an `effects/v1` principal, `run` sends a run to a runner and returns its outcome, or the failure
it answered with. It throws unless the outcome is of that run and program, its signatures verify,
and its runner is the peer (`spec/effects-v1.md`, Section 5.2). `checkTranscript` then takes the
run's transcript entries and the program goal's uses, and throws unless the entries hash to the
head the outcome signs, start that run, request only what the uses and the grant allow, and end as
the outcome says (Section 6.1). `replay` then replays them for the program (Section 6.2).

For `lean4` programs (`spec/languages/lean4.md`, Section 10), each step is decided by a checker,
not by an evaluator: `isNextAction` forms the step goal of a proposed action and its construction
`@Eq.refl ⌜a⌝`, and asks the `Check` it's given (Lean, or a checker node) whether it's accepted.
`replay` runs that over a transcript's `requested` and `halted` entries, so a transcript in which
the HTTP getter GETs a tracker doesn't replay, though `checkTranscript` passes it. As a runner,
`execute` runs a program on an input: any `Evaluate` proposes each action, `isNextAction` confirms
it before it's taken, and a request goes to `Perform` only if the goal's uses name it. It doesn't
answer `effects/v1` run calls yet.

The protocol has no call yet that reads a transcript's entries from a runner (`effects-v1.md`,
Section 11, "Transcript calls"), so `checkTranscript` takes them from wherever the caller got them.

The `cronch-protocol` package ships it compiled, as `cronch-protocol/node` (`../js/build.ts`
builds it); from this directory it's `./node.ts`:

```ts
import { call, newKey, put, serve } from "cronch-protocol/node";

const b = { key: newKey(), objects: new Map(), solve: () => undefined };
const hash = put(b, { type: "construction", term: { type: "lean4/source", release: "4.35.0", text: "rfl", links: [] } });
const served = await serve(b);
const object = await call(newKey(), { url: served.url, key: b.key.public }, { type: "fetch", hash });
```

It serves plain HTTP on 127.0.0.1, for tests and demos on one machine: the transport allows `http`
only on a loopback authority, and requires HTTPS between machines. Its descriptor is at
`/.well-known/cronch`, with its endpoint, its extensions, its key, and `max_message_bytes` of 16 MiB,
the size past which it answers `413`.

## The conformance suite

`conformance.ts` checks any node over HTTP, given its URL and key, as a requester that requires
every response to be signed by that key (`spec/signed-v1.md`, Section 8, lets it). The package
ships it as `cronch-protocol/conformance` and the command `cronch-conformance`:

```
$ npx cronch-conformance http://127.0.0.1:8787/ --key <node key>
ok    fetch of an unknown hash
ok    solve, then fetch the construction
ok    an extension call it doesn't implement
ok    a call requiring an extension it doesn't implement
ok    an unsigned call
ok    a message that doesn't conform
ok    a message that isn't a call
ok    its descriptor
ok    a message at its size limit
ok    a message over its size limit
ok    a call requiring a deadline
ok    deadline data that doesn't conform
ok    a deadline on a message that isn't a call
ok    a call requiring a budget
ok    a budget requiring a unit it doesn't count
ok    budget data that doesn't conform
ok    a budget on a message that isn't a call
ok    a poll or a cancel of an unknown job
ok    a solve that offers jobs
ok    jobs data that doesn't conform
ok    jobs data on a message that isn't a call
ok    a job call that doesn't conform
ok    its logs
ok    a commit to its log
ok    a read of a log it doesn't host
```

| Check | Sends | Passes if |
| --- | --- | --- |
| fetch of an unknown hash | `fetch` of a fresh goal's hash | `not_found`, signed, answering the call |
| solve, then fetch the construction | `solve` of a fresh goal | a failure, or a construction that a `fetch` of its hash gives back |
| an extension call it doesn't implement | `conformance-probe/v1:ping` | `unsupported`, detail `["conformance-probe/v1"]` |
| a call requiring an extension it doesn't implement | `fetch`, requiring `conformance-probe/v1` | `unsupported`, detail `["conformance-probe/v1"]` |
| an unsigned call | an unsigned `solve` | a permitted result, signed by the node |
| a message that doesn't conform | each invalid envelope of `vectors/messages.json` | HTTP 400 (`spec/transports/http.md`, Section 3.1) |
| a message that isn't a call | an unsigned goal | HTTP 202 |
| its descriptor | `GET /.well-known/cronch` at the URL's origin | HTTP 200, `application/cbor`, a valid descriptor listing the key given |
| a message at its size limit | a `fetch` of a fresh hash, padded to exactly `max_message_bytes` | `not_found`, signed, answering the call |
| a message over its size limit | the same, padded to `max_message_bytes` + 1 | HTTP 413 |
| a call requiring a deadline | a `fetch` of a fresh hash, requiring `deadline/v1` with a timeout of 60 s | `not_found`, signed, answering the call |
| deadline data that doesn't conform | an unsigned `fetch` with each of 5 bad `deadline/v1` data: a timeout of 0, no timeout, an extra key, a text timeout, a timeout not in its shortest form | HTTP 400 (`spec/deadline-v1.md`, Section 2) |
| a deadline on a message that isn't a call | an unsigned goal with a valid deadline, then with a timeout of 0 | HTTP 202, then HTTP 400 (Section 3) |
| a call requiring a budget | a `fetch` of a fresh hash, requiring `budget/v1`, limiting `budget/v1:calls` to 10 | `not_found`, signed, answering the call |
| a budget requiring a unit it doesn't count | a `fetch` limiting and requiring `conformance-probe/v1:units` | `unsupported`, detail `["conformance-probe/v1:units"]` (`spec/budget-v1.md`, Section 5) |
| budget data that doesn't conform | an unsigned `fetch` with each of 6 bad `budget/v1` data: no limits, no `limits` key, an extra key, a text limit, a unit that isn't an extension name, a limit not in its shortest form | HTTP 400 (Section 2) |
| a budget on a message that isn't a call | an unsigned goal with a valid budget, then with no limits | HTTP 202, then HTTP 400 (Section 4) |
| a poll or a cancel of an unknown job | a `jobs/v1:poll`, then a `jobs/v1:cancel`, of 16 random bytes | `jobs/v1:unknown_job`, with no detail (`spec/jobs-v1.md`, Section 4) |
| a solve that offers jobs | a `solve` of a fresh goal carrying `jobs/v1`; if answered with a job, a `poll` and a `cancel` of it | a core result, or a job whose `poll` and `cancel` each give a `jobs/v1:status` (Sections 3 to 5) |
| jobs data that doesn't conform | an unsigned `fetch` whose `jobs/v1` data is a map with a key, an array, or an integer | HTTP 400 (Section 2) |
| jobs data on a message that isn't a call | an unsigned goal with `jobs/v1` data `{}`, then a map with a key | HTTP 202, then HTTP 400 (Section 2) |
| a job call that doesn't conform | an unsigned `poll` with a 3-byte job identifier, a `cancel` with a 65-byte one, a `poll` with none | HTTP 400 (Section 5) |
| its logs | for each log the descriptor lists, `exchange/v1:read` from 0, then from where the last page ended, until a page is empty (`fetchLog`) | each page answers its read, is signed by the node with `signed/v1` required, and from 0 starts with the entry the log is named for; the entries are a log a reader accepts, hosted by the node's key (`spec/exchange-v1.md`, Sections 9.2 and 9.4). Passes if it lists none |
| a commit to its log | an `exchange/v1:commit` of a fresh digest to the first log listed, then the log read from 0 | `refused`, or an entry whose `body` is the commit's envelope as sent, and which the log then has byte for byte (Section 9.1) |
| a read of a log it doesn't host | `exchange/v1:read` of a fresh hash from 0 | `refused` (Section 9.4) |

The checks of an extension, the deadline, budget, jobs and exchange ones so far, run only if the node's descriptor lists the
extension, and print `skip` otherwise.

The padding is the advisory extension `conformance-probe/v1`, whose data is a byte string of zeros:
a node ignores it (`spec/core.md`, Section 5.2), so the padded `fetch` is answered as the plain one.

Every check that reads a response also holds it to `call`'s checks above. It exits 1 if any check
fails, with a line saying what the node did, for example:

```
FAIL  fetch of an unknown hash: the response isn't signed by the peer's key
```

`test/conformance.test.ts` runs it against this node, which passes, and against nodes broken one
way each, which must fail exactly the check aimed at that way.

## Testing

To test it, build `../js` first (its README), then:

```sh
npm ci
npm run typecheck
npm test
```
