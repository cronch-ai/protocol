# Protocol changes for the Cronch spec

The Cronch spec ([platform `docs/2026-12-14-cronch.md`](https://github.com/cronch-ai/platform/blob/main/docs/2026-12-14-cronch.md))
says what the network does: a reader folds goals from check runs under their own trust. Six
changes to this protocol follow from it. Each is one object before and after, in CBOR diagnostic
notation, with hashes shortened to names. `42(L)` is a link to the object `L`: CBOR tag 42
wrapping `L`'s content ID, the form IPFS uses for links between objects. The spec changes, vectors and code come after this
design is agreed, one PR per change.

Every change alters content hashes and vectors. Stored objects are re-encoded once.

## Languages are named by hash

Before: a goal names its language by an identifier its definition assigns.

```
{"type": "goal", "spec_lang": "lean4@1", "spec": h'...', "context": [h'D...']}
```

After: a language is an object, and a goal links to it.

```
L = {"type": "language", "name": "lean4", "rules": h'...'}
{"type": "goal", "language": 42(L), "spec": [...]}
```

- Anyone can publish a language without changing this protocol. `name` is for display only.
- `rules` are the language's encoding, acceptance, composition and negation (core "Language
  Definitions"). Changing them makes a new language; goals under the old one stay checkable.
- A language names no checker and no tool version. A new release of a language's tools is a new
  checker for the same language.

## Objects carry their links

Before: references are hashes inside opaque byte strings, so a node without the language's tools
can't read them, and each object declares them again beside the bytes. Hashes are `raw` CIDs,
which IPFS tools can't follow.

```
{"type": "construction", "goal": h'G...', "term": h'...',
 "holes": [{"type": "goal", ...}], "deps": [h'C6...', h'D...']}
```

After: every reference is a link (CBOR tag 42, a `dag-cbor` CID). A language's spec, term and
body forms are CBOR data, so their references are links too. A construction names no goal: one
construction can answer several goals, and a check run says which.

```
{"type": "construction",
 "term": ["app", ["const", ["goal", 42(H)], []], ["const", ["def", 42(D)], []]]}
```

- A node reads an object's links without the language's tools. `context`, `deps` and `holes` are
  read off the object, never declared.
- The encoding profile allows tag 42 and no other tag. Text representations become `dag-cbor`
  CIDs (`bafyrei...`), which IPFS tools follow.
- Headers go: a large part is its own block, linked like any object.
- Text forms (a Lean source file) stop being object forms. They are inputs to a translator, which
  any node may run or write.

## Constructions cite lemmas by goal

Before (`lean4` "References"): a construction uses a lemma by citing one construction of it.

```
["const", ["lemma", h'C6...'], []]      ; C6: one construction of injective_comp
```

After: it cites the lemma's goal. A hole and a lemma are the same reference; whether its goal is
closed is up to each reader.

```
["const", ["goal", 42(G_injective_comp)], []]
```

- `["lemma", h]` and `["hole", g]` merge into `["goal", g]`.
- A new construction of a lemma changes no hash above it.
- Checking a construction assumes the goals it cites, so each construction is checked once.
- `["value", 42(C), 42(G)]` stays for a use that needs a construction's term, not only its
  statement. It needs `C` accepted against `G`.

## Each language defines negation

Before: a refutation is only a platform failure reason, `cronch-record/v1:refuted`, whose detail
is the hash of a construction for the text `Not (S)`.

After: a language's `rules` MUST define `negate(goal) -> goal`. A
refutation of `g` is a construction accepted against `negate(g)`, and `solve(g)` may answer with
one (core "Correlation of Responses" is amended to allow it).

```
G = {"type": "goal", "language": 42(L), "spec": <every odd n is prime>}
check-run: construction <9 = 3 * 3>, goal negate(G), passed
```

## "All of" and "any of"

Two languages this protocol defines, whose specs are lists of goals:

```
{"type": "goal", "language": 42(ALL_OF), "spec": [42(G_fermat_4), 42(G_under_5mb)]}
{"type": "goal", "language": 42(ANY_OF), "spec": [42(G_fermat_4_lean), 42(G_fermat_4_rocq)]}
```

- `ALL_OF` is closed when one construction is accepted against every part; `ANY_OF` when any part
  is closed. Each part is checked under the reader's rule for its own language, so no checker
  exists for these two: every node folds them.
- Parts are links in strictly ascending order of their bytes, at least two, and may themselves be
  either form.
- They define no negation.

## Check runs and breaks travel between nodes

Before: `exchange/v1` sends a ruling (`"verdict": "valid"` or `"invalid"`) inside a paid exchange.
No object records which checker passed which construction against which goal.

After: two new objects, sent unsolicited or fetched like any other.

```
{"type": "check_run", "construction": 42(X), "goal": 42(G_fermat_4),
 "checker": 42(K), "verdict": "passed",
 "signed": <<{"key": <node key>, "signature": {...}}>>}

{"type": "break", "yes": 42(R1), "no": 42(R2)}
```

- A checker is named by the content hash of its program.
- A check run carries its signer's key and signatures over the rest of the object, so it stays
  signed when forwarded. A reader chooses whose check runs count for which checker, and anyone can
  rerun `K` on `X` against `G_fermat_4` and sign the result.
- A break holds two check runs by the same checker, both `passed`, against `g` and `negate(g)`.
  Anyone verifies it by rerunning that checker on both. A node that holds a break passes it on.

## Order

1. Objects carry their links, and languages are named by hash: one re-encoding.
2. Constructions cite lemmas by goal.
3. Negation.
4. "All of" and "any of".
5. Check runs and breaks.

Each step is a spec change with vectors, then the crate, then a release. The platform migrates its
store once, after step 1.
