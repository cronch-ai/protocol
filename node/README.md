# A minimal reference node

A Cronch node in TypeScript, built only on the `cronch-protocol` package in `../js`: every
encoding, content hash and signature is the package's, so this directory has no CBOR or crypto of
its own. It answers the core's two calls over the HTTP transport, signed with `signed/v1`:

- `solve`: with whatever construction or failure its `solve` function returns, else `unsolved`.
  The function gets the call's verified signer, or `undefined` for an unsigned call, so a node can
  refuse unsigned solves by returning `signatureRequired` (`signed/v1:required`).
- `fetch`: with an object it holds, else `not_found`.
- any extension call: `unsupported`, naming the extension.

As a requester, `call` signs a call for a peer, sends it, and throws unless the response is signed
by the peer's key, answers that call, has a result the call permits, and, for `fetch`, hashes to
the hash asked for. It does not check a construction against its goal: that is the requester's
next step (`spec/core.md`, Section 6.3).

As an `effects/v1` principal, `run` sends a run to a runner and returns its outcome, or the failure
it answered with. It throws unless the outcome is of that run and program, its signatures verify,
and its runner is the peer (`spec/effects-v1.md`, Section 5.2). `checkTranscript` then takes the
run's transcript entries and the program goal's uses, and throws unless the entries hash to the
head the outcome signs, start that run, request only what the uses and the grant allow, and end as
the outcome says (Section 6.1). It doesn't replay them (Section 6.2).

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

It serves plain HTTP on 127.0.0.1, for tests and demos on one machine. The transport requires
HTTPS between machines, and a node descriptor at `/.well-known/cronch`, which this node doesn't
serve yet.

To test it, build `../js` first (its README), then:

```sh
npm ci
npm run typecheck
npm test
```
