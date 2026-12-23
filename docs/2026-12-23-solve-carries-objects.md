# A solve carries the objects its goal links

A goal that comes from a file no node has read can't reach a node today. `solve` carries the
goal, but not what the goal links to, and a node needs those to read the goal at all. This change
expands the protocol: a `solve` may carry them.

## The gap, on a real goal

`vectors/lean4/Holes.lean` has:

```lean
def double (n : Nat) : Nat := n + n
theorem double_even (n : Nat) : double n % 2 = 0 := sorry
```

Translated (`vectors/lean4.json`, the `holes` translation), `double_even`'s goal is
`bafyreiabw6pj...rskb6q`. It links to 279 objects in all. 277 of them are reached through its
language, which every node that answers lean4 goals already has. The other 2 are the goal itself
(838 bytes) and the definition of `double`, `bafyreih4lerg...kv54fe` (440 bytes).

Say `by cronch` sends that goal from an editor, in a file no node has filled. The `solve` holds
the goal, so the node has the goal. But the goal links `double`, and the node has no way to get
it:

- It can't `fetch` it from the requester. An editor has no endpoint, so nothing can call it.
- It can't `fetch` it from another node. No node has read this file.

So the node can't check an answer, show the goal on a page, or let anyone post a bounty on it.
Today the platform answers this `solve` from its records, finds nothing, and keeps nothing.

Compare `two_mul_step : ∀ n : Nat, n + n = 2 * n`. Its goal links only its language, so it
already works. The gap is exactly the objects outside the language.

The two ways the protocol has today don't close it:

- **Send each object first, unsolicited** (`core.md` Section 5.1). The receiver answers `202` and
  may keep them or not. But nothing ties them to a goal, so a node that keeps them keeps whatever
  anyone sends. The platform keeps none, because it doesn't host arbitrary content. It also costs
  one request per object (prod allows 60 a minute).
- **Answers by reference, fetched on demand** (the minimum-context rule, settled 12-23). That
  works because the node that answers has an endpoint to fetch from. The editor doesn't.

## The change

`solve` gets one optional key, `objects`: objects the goal links to, at any depth, that the
requester supplies.

```cddl
solve = {
  "type": "solve",
  "goal": goal,
  ? "objects": [+ object],
}
```

The `double_even` request, in diagnostic notation:

```
{
  "type": "solve",
  "goal": {"type": "goal", "language": 42(h'...'), "spec": ...},
  "objects": [
    {"type": "definition", "language": 42(h'...'), "body": ...}
  ]
}
```

That is 440 bytes more than today's request.

The rules:

1. **Only what the goal links.** Every object in `objects` is **reachable**: a link of the goal,
   or a link of another object in `objects` that is reachable. A receiver discards a message that
   carries an object that isn't (`core.md` Section 8). So `objects` can't be used to upload
   anything else.
2. **Each once, in order.** In strictly ascending order of content hash, which rules out
   repeats. The goal itself is not in it.
3. **The receiver computes every hash itself.** As with `fetch` (`core.md` Section 6.2), it
   trusts no hash it is told.
4. **The goal's meaning doesn't change.** The goal is the same goal, with the same content hash,
   whether or not the objects come with it. A responder answers the same way, except that it
   doesn't need to find those objects itself.
5. **Keeping them is up to the responder.** It MAY keep the goal and the objects, as it may keep
   any object (`core.md` Section 4), and then answer `fetch` for them. It SHOULD check a
   definition before keeping it (`core.md` Section 4.4).
6. **Send only what the responder lacks, where it can be known.** A requester SHOULD leave out an
   object that is reachable from a language in the responder's descriptor (`http.md` Section 4).
   For `double_even` that leaves only `double`.

This works for every `solve`: unsigned (the free lookup), signed (a task under `jobs/v1`), and an
`exchange/v1` offer, which is a `solve` too. So it also fills the gap that tactic PR 4 found: no
call could hand a node a goal's objects before a bounty.

## What it breaks

`solve` is a closed map, so a node on today's release discards a `solve` that has `objects`.
That's the usual cost of a wire change, paid the usual way: one protocol release, then the
platform and the tactic pin it. A `solve` without `objects` is unchanged, so every request sent
today stays valid.

## Why in the core, not in an extension

The goal is a core object, and links and `fetch` are core. `objects` is the push side of `fetch`,
for a requester that can't be fetched from. As an extension it would be an advisory byte string
that a node is free to ignore, and the requester couldn't tell whether the node read it. In the
core, a node on the new release reads it.

## Build, after a go

One PR each, in order:

1. Protocol: `core.md` Section 6.1 and `core.cddl`; vectors in `messages.json` (the
   `double_even` solve, valid; a solve carrying an object the goal doesn't reach, discarded; two
   objects out of order, discarded) and `check.py`; Rust crate and npm; the reference node keeps
   them; then a release.
2. Platform: the gateway reads `objects`, checks the definitions, and keeps the goal and its
   objects, so the goal has a page at `cronch.org/goals/<cid>`. That page's "Post a bounty" and
   "Start a private task" buttons stay disabled for now (Nolan, 12-23).
3. Tactic: the helper's free lookup sends the goal's objects outside the node's languages.

## Open questions

1. **Should a node keep the goal of an unsigned `solve`?** The protocol leaves it to the node
   (rule 5). For the platform, I recommend yes: it is what gives the goal a page, and rule 1
   bounds what it keeps to one goal and what that goal links. A node can still refuse to keep
   anything, for example past a size.
2. **Should a node say which objects it lacks?** For example a failure `missing` that lists
   them, so a requester can send only those. I recommend not now. Rule 6 already gets
   `double_even` down to one object, and a requester that can't tell sends a little more. It can
   be added later without breaking anyone.
3. **A carried object that isn't reachable: discard the message, or ignore the object?** I
   recommend discard (rule 1). It is the same as every other malformed message, and a sender
   learns at once that it built the request wrong.
