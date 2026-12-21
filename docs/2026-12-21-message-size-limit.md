# A node declares its message size limit

Every node has a largest message it will take, and today no node can tell another what it is.
`core.md` Section 8 lets a receiver discard "any message that exceeds a size it is willing to
process", and `http.md` Section 3.1 lets it answer such a message `413 Content Too Large`. The
size itself is nowhere a sender can read.

The two nodes we run already differ by 16 times:

| Node | Limit | Where it is set |
| --- | --- | --- |
| reference node (`node/node.ts`) | 16 MiB (16,777,216 bytes) | `maxMessage` |
| platform federation gateway | 1 MiB (1,048,576 bytes) | `most_bytes` in `federation_gateway/shell/service.gleam` |

So a 2 MiB message that the reference node answers gets `413` from the platform, and the sender
only learns that by sending it.

HTTP has no standard field that advertises a server's largest request body, so the place for it
is the one document in which a node already says what it implements: its **descriptor** at
`GET /.well-known/cronch` (`http.md` Section 4).

## The change

One new key in the descriptor, `max_message_bytes`, required:

```cddl
descriptor = {
  "type": "node",
  "endpoint": tstr,
  "versions": [+ uint],
  "extensions": [* namespace],
  "languages": [* link],
  "keys": [* key],
  "max_message_bytes": uint,
}
```

The reference node's descriptor, in diagnostic notation:

```
{
  "keys": [h'...'],
  "type": "node",
  "endpoint": "https://node.example/",
  "versions": [1],
  "languages": [],
  "extensions": ["signed/v1"],
  "max_message_bytes": 16777216
}
```

What it means, as two rules on the receiver and one on the sender. `N` is the value in the
node's current descriptor, and the size of a message is the length of its envelope's encoding,
the content of the `POST` after any `Content-Encoding` is removed:

1. A message of at most `N` bytes is processed as `core.md` Section 8 says: never answered `413`.
2. A message of more than `N` bytes is answered `413 Content Too Large`, with no content, and not
   processed. Today this is a MAY; it becomes a MUST.
3. A sender that holds the descriptor SHOULD NOT send a message larger than `N`.

The rest of `http.md` is unchanged. In particular `429` and `503` still let a node refuse a
message of any size for now, and a descriptor is still advice: one that is out of date may name
a larger limit than the node has, and the sender sees `413`, as today.

Why the number lives in a required key, not an optional one: every node has a limit, whether it
writes it down or not, so a descriptor without one would leave the sender exactly where it is
today. Required is also one shape for everyone to read.

Why bytes of the envelope, not of the HTTP request: the envelope is what the core defines and
what every transport carries. Headers, chunking and compression are the transport's business.

## What it breaks

The descriptor is a closed map, so a node on today's `http.md` rejects a descriptor that has the
new key, and a node on the new `http.md` rejects one that lacks it. That is the usual cost of a
change to the wire, paid the usual way: one protocol release, and the platform pins it
(one version everywhere). The platform's gateway already serves a descriptor, so its build
adds the key with its `most_bytes`.

## How the conformance suite checks it

The suite (`node/conformance.ts`) gets the limit from the node itself:
`GET <origin of the URL>/.well-known/cronch`, then two checks, one each way. Both send the same
call, a `fetch` of a fresh hash no node holds, padded to an exact size.

The padding is an advisory extension, `conformance-probe/v1` (the namespace the suite already
uses as its probe), whose data is a byte string of `k` zero bytes. The receiver ignores it
(`core.md` Section 5.2: "A receiver ignores any advisory extension it does not implement"), so
the padded call is answered exactly like the unpadded one.

Hitting an exact size is arithmetic. A CBOR byte string of `k` bytes takes `k` bytes plus a
header, and for `65,536 <= k < 2^32` the header is always 5 bytes. So:

```
B = size of the signed call with the padding left out (the extension absent)
P = 21 + 5 = 26: the key "conformance-probe/v1" (20 characters, 1-byte header), and the
    5-byte header of the padding
k = N - B - P            padding that makes the message exactly N bytes
```

For the reference node, `N = 16,777,216` and `B` is a few kilobytes at most (an ML-DSA-65 signature alone is 3,309 bytes), so `k` is just under
16 MiB, well inside the 5-byte-header range. The suite builds the envelope with that `k`, signs
it, and asserts its encoding is `N` bytes long before sending it, so a wrong `B` fails the suite
itself, not the node.

| Check | Sends | Passes if |
| --- | --- | --- |
| a message at the limit is answered | the fetch, padded to `N` bytes | `200`, a response signed by the node, result `not_found` |
| a message over the limit is answered `413` | the same, padded to `N + 1` bytes | `413` |

And one check of the descriptor itself: it is served with `200` and `application/cbor`, decodes
under `http.cddl` with the order rules of `http.md` Section 4, and its `keys` contain the key the
suite was given.

On the reference node: it serves its descriptor at `GET /.well-known/cronch`, with
`max_message_bytes` taken from its `maxMessage` constant, so the number it declares and the
number it enforces are one value. Its `413` path already counts the body as it streams in, so
the `N + 1` check never buffers more than `N + 1` bytes.

## Open questions

1. **The reference node serves plain HTTP on `127.0.0.1`, and a descriptor's `endpoint` must be
   `https`.** So the reference node, as the suite tests it, can't serve a valid descriptor. I'd
   allow `http` for loopback hosts only (`127.0.0.1`, `::1`, `localhost`), the same exception
   browsers make for secure contexts
   ([W3C Secure Contexts](https://www.w3.org/TR/secure-contexts/#is-origin-trustworthy),
   "potentially trustworthy" origins). The other way is a `--max-message-bytes` flag on the suite
   in place of reading the descriptor, which leaves the descriptor untested locally.
2. **A floor.** Should every node have to take messages of at least some size, say 1 MiB, so a
   sender with no descriptor can still rely on something? I'd leave it out for now: no message
   we send is near 1 MiB, and a floor can be added later without breaking anyone.

Not in scope: responses. A requester bounds the size of the responses it reads itself, and
nothing it could declare would make the responder send a smaller one.
