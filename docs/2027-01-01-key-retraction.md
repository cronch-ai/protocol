# A node retracts its key, and may name the key that replaces it

A key signs messages, check runs and tools (`spec/signed-v1.md`, Sections 4, 10 and 11). Once its
private key leaks, anyone can sign as it, and its owner has no way to say so: Section 1.1 leaves
"the distribution and revocation of keys" out of scope, and Section 12 says "a node stops counting
the check runs of a key by no longer choosing that key". Each node has to hear of the leak itself.

This is an expansion: a new extension, `retraction/v1`, with one signed statement, one call and its
result. It changes no object and no byte of `signed/v1`.

## The rule

```cddl
retraction = retract / rotate

retract = {
  "type": "retraction/v1:retract",
  "key": key,                        ; the key retracted (signed-v1.cddl)
  "signature": signatures,           ; by `key`
}

rotate = {
  "type": "retraction/v1:rotate",
  "key": key,
  "successor": key,                  ; MUST differ from `key`
  "signature": signatures,           ; by `key`
  "successor_signature": signatures, ; by `successor`
}

find = { "type": "retraction/v1:find", "key": key }
found = { "type": "retraction/v1:found", "key": key, "retractions": [* retraction] }
```

- **Signed bytes.** The 21-byte prefix `cronch/retraction/v1` and a zero byte, then the statement
  without `signature` and `successor_signature`. Every public key of `key`, and of `successor` in a
  `rotate`, signs those same bytes, as `signed-v1.md` Section 4 signs an envelope. The prefix is
  new, so a retraction is never a check run, a tool or an envelope (Sections 3, 10.1, 11.1).
- **Verifies** if every signature verifies by `signed-v1.md` Sections 5.1 and 5.2. A retraction
  that does not verify is ignored.
- **Retracted.** A node that holds a retraction of K that verifies MUST NOT count K's check runs
  (`spec/core.md`, Section 4.5), take K's tools as K's (Section 4.6), or take K as an accepted key
  under `signed-v1.md` Section 7. This holds for every statement K ever signed, and forever: a
  retraction can't be withdrawn.
- **Successor.** A node that had chosen K MAY choose S in its place when it holds a `rotate` of K
  to S and no retraction of K that names another successor. Two that name different successors
  show that two parties hold K. The node then follows neither, and K is retracted all the same.
- **Finding.** `retraction/v1:find` is a call that permits `found` and a failure. Any node may
  answer it with the retractions of `key` that it holds, as any node answers `fetch` (core
  Section 4): each retraction proves itself, so the answering node needs no trust. A node stores
  every retraction that verifies and that it receives.

## One example

N signs check runs with K1. K1's online copy leaks, and the thief signs a check run R2 that says
a wrong construction C′ passes goal G. N takes K1's offline copy, makes K2, and signs:

```
{
  "type": "retraction/v1:rotate",
  "key": {"Ed25519": h'3d40…' / 32 B /, "ML-DSA-65": h'9a11…' / 1952 B /},        / K1 /
  "successor": {"Ed25519": h'fc51…' / 32 B /, "ML-DSA-65": h'07be…' / 1952 B /},  / K2 /
  "signature": {"Ed25519": h'…' / 64 B /, "ML-DSA-65": h'…' / 3309 B /},             / by K1 /
  "successor_signature": {"Ed25519": h'…' / 64 B /, "ML-DSA-65": h'…' / 3309 B /}    / by K2 /
}
```

Node B counts K1's check runs. It sends `{"type": "retraction/v1:find", "key": K1}` to any node
it knows, gets this `rotate` back, and verifies four signatures. B stops counting R2, and also R1,
the honest check run N signed with K1 before the leak: B can't tell the two apart, since neither
carries a time. B chooses K2 in K1's place. N signs R1's fields again with K2, a new check run R1′
(a second signer's check run is a second object, core Section 4.5), and B counts R1′.

If the thief signs a `rotate` of K1 to its own K3, B follows neither successor. K1 stays
retracted, and B's operator chooses between K2 and K3 as it chose K1.

## Why an extension, and why these shapes

- **Not core.** A node that ignores retractions still interoperates: it keeps counting a key that
  others have dropped, which is its own choice of keys (`signed-v1.md`, Section 12). That is the
  test for an extension (`CONTRIBUTING.md`, "Minimal core").
- **Not a new object.** The object kinds are a closed list (`object` in `core.cddl`), and a reader
  looks a retraction up by key, not by hash, so `fetch` wouldn't find it. It is a signed statement,
  as `exchange/v1`'s head is (`exchange-v1.md`, Section 9.3).
- **Not in `signed/v1`.** It authenticates a key; which keys a node accepts is policy, which its
  Section 1.1 keeps out. That section gains one sentence pointing here.
- **Signed by the key it retracts.** A thief who retracts a stolen key takes nothing its owner
  still has. The offline copy lets the owner sign after the online copy is gone; OpenPGP's
  revocation certificate, made ahead and kept offline, is the same statement signed early
  ([RFC 9580, Section 5.2.1.11](https://www.rfc-editor.org/rfc/rfc9580#section-5.2.1.11)).
- **Signed by the successor too.** Without `successor_signature`, anyone who holds K could hand
  K's standing to a key they don't hold. TUF signs a new root with both the old and the new root
  keys for the same reason
  ([TUF, Section 5.3](https://theupdateframework.github.io/specification/latest/#update-root)).
- **Every statement, not those after a point.** The core has no notion of time (Section 6.4), and
  a check run has no field for a time or a sequence number, so "signed after the leak" means
  nothing a reader can check. Statements stay valid until their key is retracted, then none does.

## Specs and programs

All kinds alike: a retraction changes which check runs and tools a node counts, never a goal, a
construction or a checker.

## Decisions

- Nolan, 2027-01-01 (map review): a node can retract its key.
- Nolan, 2027-01-01: an offline copy of the node's key exists.
- Nolan, 2027-01-01: signed statements are append-only, and each stays valid unless its key is
  retracted.

## Open questions

1. **A separate recovery key?** TUF's offline root keys name the online ones, so a leak of an
   online key never reaches the root. Here the offline copy is the same key, so a thief can contest
   a rotation (example above). A recovery key R would have to be named before the leak, and with no
   clock a thief holding K could name an R′ just as well; only a reader that pinned R out of band
   would be helped. **Recommendation: no recovery key in v1. A contested rotation falls back
   to each operator choosing keys again, as today.**
2. **Keep some of K's statements?** Options: a per-key sequence number (changes the bytes of every
   check run and tool, core Sections 4.5 and 4.6); "what this reader saw before the retraction"
   (two nodes then disagree about one check run); or a list of hashes in the retraction that stay
   valid (a thief's `rotate` can list its own). **Recommendation: none. The successor signs again
   what its owner stands by, at over 5 KB per check run, nearly all K2's key and signatures.**
3. **A reason, such as OpenPGP's "superseded" or "compromised"?** **Recommendation: no. A reader
   can't check it, and it would change nothing the reader does.**
4. **Publish retractions in a log**, as Certificate Transparency and Rekor do, so that a node
   can't hide one it holds? `find` already works against any node, and one honest answer is enough.
   **Recommendation: not in v1. If withholding is seen, put retractions in `exchange/v1` logs,
   which have witnesses (`exchange-v1.md`, Section 9.3).**
5. **Carry retractions unasked**, in an envelope's `ext`, so they spread with the check runs they
   retract? **Recommendation: yes, as advisory `retraction/v1` data holding `[+ retraction]`,
   which a node that doesn't implement it ignores (core Section 5.2). A node that retracted K1
   also lists K2, not K1, in its descriptor's `keys` (`spec/transports/http.md`, Section 4).**
