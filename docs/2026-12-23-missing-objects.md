# A node says which objects it lacks

A `solve` can carry the objects its goal links (`core.md` Section 6.1). The requester picks them
by leaving out what the node's languages reach. When it can't tell what else the node has, it
either sends too much or too little, and if it sends too little the node has no way to say so.
This change expands the protocol: a node answers a `solve` with a failure, `missing`, that lists
the content hashes it lacks, and the requester sends the `solve` again with those objects.

This is issue 195, the open question deferred by the design in PR 194.

## The round trip, on a real goal

`vectors/lean4/Holes.lean` has:

```lean
def double (n : Nat) : Nat := n + n
theorem double_even (n : Nat) : double n % 2 = 0 := sorry
```

Its goal is `bafyreiabw6pj...rskb6q`. It links its language and one other object, the definition
of `double`, `bafyreih4lerg...kv54fe` (440 bytes). Say a requester sends the goal alone, because
it can't tell whether the node already read `Holes.lean`:

```
-> {"type": "solve", "goal": <double_even>}
<- {"type": "failure", "reason": "missing",
    "detail": << [h'1220' + <digest of double>] >>}
-> {"type": "solve", "goal": <double_even>, "objects": [<double>]}
<- an answer, or unsolved
```

If the node had `double`, the first `solve` gets an answer and there is no second. So a requester
that sends nothing it isn't sure about pays one extra round trip, and only when the node really
lacks something.

## The change

One new core reason, next to `unsolved`, `unsupported` and `refused`:

`missing`
: The responder lacks objects the goal links, and could not get them. `detail` lists them.

```cddl
missing-detail = [+ hash]
```

The rules:

1. **Always a detail.** A `missing` failure carries a `detail`: one data item matching
   `missing-detail`, the content hashes in strictly ascending bytewise order, each once. `hash`
   is the same 34-byte value as `fetch`'s.
2. **Only hashes it can name.** Each listed hash is a link of the goal, or a link of an object the
   responder has that the goal reaches. The responder can't list deeper than that: until it has
   an object, it doesn't know what that object links.
3. **It lists every hash it can name and lacks**, not just the first one, so one more round
   is enough whenever the requester sends rule 4's closure.
4. **The requester sends each listed object and what it reaches.** Everything reachable from a
   listed hash, minus what the node's languages reach (`core.md` Section 6.1). That's why rule 2's limit
   costs nothing in the usual case: see the example below.
5. **It never hides an answer.** A responder that has a construction for the goal returns it,
   whatever it lacks. `missing` is for when the missing objects stop it from attempting the goal,
   or from keeping it.
6. **The requester may stop.** Resending is a SHOULD, not a MUST. A requester that doesn't have
   a listed object, or gets `missing` again for a hash it already sent, treats it as `unsolved`.
7. **A malformed `missing` is discarded**, as a malformed `unsupported` is today (`core.md`
   Section 6.3): no detail, an empty list, or hashes out of order or repeated.

### Why rule 2 lists only what it can see

Take a goal `G` that links `quad`, which links `double`, and a node that has neither. The node
has `G`, so it sees the link to `quad`, but it has never seen `quad`, so it can't know `quad`
links `double`.

```
G --> quad --> double

node has: G
node can name: quad
detail: [quad]
requester sends: quad, double     (rule 4: quad and what it reaches)
```

Listing "every missing object" would need the node to know links it has never seen, which it
can't. Listing only the goal's direct links would be the same as rule 2 here, but wrong one
level down: if the requester carried `quad` but not `double`, the node now sees `double` and
must be able to say so. Rule 2 covers both.

## What it breaks

Nothing. A receiver treats a reason it doesn't recognize as `unsolved` (`core.md` Section 5.3),
so a requester on today's release that gets `missing` just sees `unsolved`. A responder on
today's release never sends it.

## Why in the core, not an extension

It answers a core call about core objects and links, and it's the answer side of `solve`'s core
`objects`. An extension reason (`foo/v1:missing`) would work on the wire, but every node that
reads `objects` wants it, and the reason is the protocol's own word for "send me these".

## Build, after a go

One PR each, in order:

1. Protocol: `core.md` Sections 5.3 and 6.3, `core.cddl`; vectors in `messages.json` (a valid
   `missing` response for `double_even`; discarded: no detail, empty list, out of order,
   repeated) and `check.py`; Rust crate and npm (`Reason::Missing` with its hashes); the
   reference node answers `missing` when a `solve`'s goal links an object it lacks; then a
   release.
2. Platform: on a lookup that finds no answer, the gateway answers `missing` when the goal links
   objects it neither has nor was sent, instead of keeping a goal it can't show.
3. Tactic: the helper resends once on `missing`, carrying the listed objects and what they reach.

## Decided (Nolan, 2026-12-23)

1. **The shape above:** a core reason `missing`; `detail` always present, `[+ hash]` in ascending
   order; the responder lists every hash it lacks and can see (rule 2), and the requester sends
   each listed object with what it reaches (rule 4); `missing` never hides an answer; resending
   is a SHOULD; a malformed `missing` is discarded.
2. **A node may `fetch` a missing object elsewhere before answering `missing`.** Allowed, not
   required: "could not get them" leaves it to the node.
3. **No cap on the list in the core.** The goal's links plus what the node holds bound it, and a
   node can answer `refused` past a size it won't handle.
