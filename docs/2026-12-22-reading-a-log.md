# A node says which logs it hosts, and a client reads them by a call

`exchange/v1` defines a bounty's log, its entries, and what a reader must reject (Section 9.2),
but no standard way to find a node's logs or get their entries. Section 9.2 says only that
"Section 12 specifies one way of publishing a log" (a Git branch), and "others are outside the
scope of this document".

So each node makes one up. The platform's federation gateway serves its one log at `GET /log`:
the encoding of an array of byte strings, each an entry's encoding, oldest first. A client has to
know that path, and learns the log's name only by hashing the first entry it gets back. The
reference node hosts no log at all, and the conformance suite can't check a log it can't find.

This is an expansion: two additions to `exchange/v1` and one key in the HTTP descriptor.

## The change

### 1. Finding a node's logs: one optional key in the descriptor

```cddl
descriptor = {
  "type": "node",
  "endpoint": tstr,
  "versions": [+ uint],
  "extensions": [* namespace],
  "languages": [* link],
  "keys": [* key],
  "max_message_bytes": uint,
  ? "logs": [+ hash],
}
```

`logs`
: The names of the logs that the node hosts (`exchange-v1.md`, Section 9), in strictly ascending
  order. Present only if the node hosts at least one, and then its `extensions` MUST contain
  `exchange/v1`.

The precedent is `keys`: a `signed/v1` thing that the descriptor already carries, because the
descriptor is where a node says what it has. Present-only-if-non-empty keeps one encoding for
"no logs", and leaves every node that doesn't host a log unchanged.

### 2. Reading a log: one call and its result

```cddl
read = {
  "type": "exchange/v1:read",
  "log": hash,
  "from": uint,
}

entries = {
  "type": "exchange/v1:entries",
  "log": hash,
  "from": uint,
  "entries": [* bstr],
}
```

`exchange/v1:read` is a call that permits the result `exchange/v1:entries` and a failure. It is
not one of the calls a host appends (Section 9.1), so reading never changes a log. It needs no
`signed/v1`: anyone may read.

The rules, one per line of code:

1. A host that hosts the log named `log`, with `n` entries, answers with `entries` whose `log`
   and `from` are the call's, and whose `entries` are the encodings of the entries at positions
   `from`, `from + 1`, ..., in order.
2. If `from < n`, `entries` has at least one element. If `from >= n`, it is empty.
3. The host chooses how many to send, for example to keep the response small. A reader that
   wants the rest reads again from `from + len(entries)`.
4. The response MUST carry `signed/v1`, signed by the host's key (the log's `host` term).
5. A node that doesn't host the log answers with the reason `refused`.

A reader reads from 0 until it gets an empty `entries`, and then reads the log as Section 9.2
already specifies. Nothing about what makes a log valid changes.

Why rule 4: the host already signs each entry when it appends it (Section 9.1). Signing what it
*shows* as well means two reads that disagree, say two different entries at position 3, are
proof that the host showed two logs, with no witness needed. A platform node signs every response
anyway, so this costs nothing.

Why entries as byte strings, not maps: an entry's hash is the SHA-256 of its exact bytes, so the
reader hashes what it received. It is also what `GET /log` and the log vectors already send.

## One example

The first vector of `vectors/exchange-v1-log.json` is the log of the bounty that Section 11.4
works through. Its 9 entries, as `model.py` prints them:

```
  0  time  0     94 bytes  terms
  1  time  0    888 bytes  solve
  2  time  1    256 bytes  exchange/v1:commit
  3  time  1    465 bytes  exchange/v1:reveal
  4  time  4    256 bytes  exchange/v1:commit
  5  time  4    383 bytes  exchange/v1:reveal
  6  time 10    256 bytes  exchange/v1:commit
  7  time 10    383 bytes  exchange/v1:reveal
  8  time 21    396 bytes  exchange/v1:head
name = hash of entry 0 = bafyreigdakj4vj4lkzwo6lc47y6h32q6kgwusmdn7gilrgo6eciw25k4qe
```

Its host's descriptor, in diagnostic notation (`L` is that name as a hash, `h'01711220' || SHA-256`
of entry 0):

```
{
  "keys": [h'...'],
  "logs": [L],
  "type": "node",
  "endpoint": "https://node.example/",
  "versions": [1],
  "languages": [],
  "extensions": ["exchange/v1", "signed/v1"],
  "max_message_bytes": 1048576
}
```

A reader, with a host that sends at most 1,000 bytes of entries per answer:

| Call | Answer: `entries` at positions |
| --- | --- |
| `{"type": "exchange/v1:read", "log": L, "from": 0}` | 0, 1 (982 bytes) |
| `{"type": "exchange/v1:read", "log": L, "from": 2}` | 2, 3, 4 (977 bytes) |
| `{"type": "exchange/v1:read", "log": L, "from": 5}` | 5, 6 (639 bytes) |
| `{"type": "exchange/v1:read", "log": L, "from": 7}` | 7, 8 (779 bytes) |
| `{"type": "exchange/v1:read", "log": L, "from": 9}` | none: the reader has all 9 |

The model, `docs/2026-12-22-reading-a-log/model.py`, plays the host and the reader on that
vector with three budgets, counting the final empty read: no limit (2 reads), 1,000 bytes (5
reads, the table above), and 1 byte, which still gets one entry per read by rule 2 (10 reads).
Each time the reader gets all 9 entries, checks each `prev` against the hash of the entry before, and checks that the hash of entry 0 is the vector's `log`.

```
pip install cbor2 && python3 docs/2026-12-22-reading-a-log/model.py
```

## What it builds on, after a go

One PR each, in order:

1. **Spec** (`feat:`): the descriptor key in `http.md` and `http.cddl`; `read` and `entries` in
   `exchange-v1.md` (a new Section 9.4) and `exchange-v1.cddl`; Section 9.2's "outside the
   scope" sentence points at 9.4. Vectors: a `read` and its `entries` in `exchange-v1.json`, and
   descriptors with and without `logs` in `http.json`.
2. **Reference node** (`feat:`): hosts one log (the package already has `openLog`,
   `appendEntry`, `entryResult`), lists it in its descriptor, answers `read`.
3. **Conformance suite, exchange section**: if the descriptor lists a log, read it from 0; it
   passes Section 9.2; post a commit, get an entry; read again from the old size, and that entry
   is there with the same bytes. Then broken nodes that fail each check once.
4. **Platform**: release pinned, the gateway lists its log and answers `read`; then a contract PR
   removes `GET /log`. The gateway opens its log at the first read today; it would open it when
   it first serves its descriptor instead.

## Decisions

None yet. Nolan, 2026-12-22: "I think we should probably standardize a place to put the log / a
way to find it."

## Open questions

1. **Find logs in the descriptor, or by a call** (`exchange/v1:logs`)? **The descriptor**: it's
   where a node already says what it has, a client fetches it anyway, and it adds no call.
2. **`logs` optional and non-empty, or required and possibly empty**, as `keys` is? **Optional**:
   a node that doesn't implement `exchange/v1` shouldn't have to say anything about logs, and
   existing descriptors stay valid.
3. **Read by a call, or by a `GET` at a standard path** (say `/.well-known/cronch/log/<name>`)?
   **By a call**: it works over any transport, nodes talk only over the protocol wire, and a
   signed answer is evidence (rule 4). A `GET` is HTTP-only and unsigned.
4. **Keep `GET /log` as an alias?** **No**: remove it once the platform answers `read`, so there
   is one way.
5. **Keep Section 12, the log as a Git branch?** **Yes, unchanged**: it's a way to publish a
   log alongside a repository, not a way to find one on a node.
