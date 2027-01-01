# Check runs become check receipts, and counting becomes trust

This doc renames two terms and one field. **Check run** becomes **check receipt**, **counts**
becomes **trusts**, and the `verdict` field becomes `result`. Nolan chose the words on 2027-01-01:
"verdict" sounds too authoritative, and a receipt records only what a run returned, not that it is
true. Only the names change. No rule changes.

It expands: the wire names change, so the content hash of every check run changes. The migration
is below.

## The words

| Today                          | After                              | Where                             |
| ------------------------------ | ---------------------------------- | --------------------------------- |
| check run                      | check receipt                      | every spec, 88 places             |
| a node **counts** a check run  | a node **trusts** a check receipt  | core 1.3, 4.5; reuse/v1; exchange/v1 |
| `"type": "check_run"`          | `"type": "check_receipt"`          | core.cddl `check-run` -> `check-receipt` |
| `"verdict": "passed"/"failed"` | `"result": "passed"/"failed"`      | core.cddl                         |
| prefix `cronch/check-run/v1`   | prefix `cronch/check-receipt/v1`   | signed/v1 Section 10              |
| `signed-v1-check-runs.json`    | `signed-v1-check-receipts.json`    | vectors                           |

A receipt's definition, for core 1.3: a check receipt is a signed statement that one checker,
run on one construction against one goal, returned `passed` or `failed`. It records what the run
returned. Whoever reads it decides whether to trust it.

Left alone: `exchange/v1:ruling`'s `"verdict": "valid"/"invalid"`. A ruling is an arbiter's
decision on a bounty, not a run's output, so "verdict" fits there.

## One example

The same check, before and after, signed by key N:

```
{"type": "check_run",     "construction": 42(h'01...C'), "goal": 42(h'01...G'),
 "checker": 42(h'01...K'), "verdict": "passed", "signed": h'...'}

{"type": "check_receipt", "construction": 42(h'01...C'), "goal": 42(h'01...G'),
 "checker": 42(h'01...K'), "result": "passed",  "signed": h'...'}
```

The signed bytes start with the new prefix, so N signs again. The hash differs, and the feature PR
gives both hashes in `vectors/signed-v1-check-receipts.json`.

## Migration

- For one release, a node reads both `check_run` and `check_receipt`, and signs only
  `check_receipt`.
- A node re-signs the check runs it holds as check receipts. It does not rerun any checker: the
  result is the same one it already signed.
- The release after that drops `check_run`.

## With run receipts (PR 223)

PR 223 proposes a run receipt for any program, with check runs as one case of it. If it lands, the
check receipt is a run receipt whose program is a checker, and this doc's renames apply to that
case. The two fit either way. **Rec: land this rename first**, so PR 223 is written in the new
words.

## Specs and programs

n/a: no goal or construction changes. Check receipts on proofs, pure programs and effectful
programs are renamed the same way.

## Decisions

- Nolan, 2027-01-01: "check receipt", not "verdict". "Receipt is fine. Just make sure it's
  explicit."
- Nolan, 2027-01-01: rename in the protocol spec, including `verdict`, as one PR.

## Open questions

1. **`result` or `outcome` for the field?** **Rec: `result`**, the plainest word. effects/v1
   already uses "outcome" for something else.
2. **Rename `reuse/v1:runs` to `reuse/v1:receipts`?** Its `runs` request asks for check runs
   by construction, goal and checker. **Rec: yes, in the same feature PR**, so no message keeps
   the old name.
