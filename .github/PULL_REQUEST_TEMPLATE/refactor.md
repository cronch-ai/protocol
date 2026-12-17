<!-- Refactor (contraction). Title: `refactor: ...`. Rules: CONTRIBUTING.md, "Expand or contract".
Delete these comments. -->

## What it contracts onto

<!-- The shared abstraction, and every place moved onto it (file and function). If the abstraction
is new, the design doc that names it. -->

## Old name, new name

<!-- One row per public name (Rust or JS) removed or renamed. `git grep -n <old name>` comes back
empty. -->

| Old | New |
| --- | --- |

## Same bytes

- [ ] `git diff vectors/` is empty, and `tests/vectors.rs` and `vectors/check.py` pass
- [ ] `cargo verus verify -p cronch-protocol` passes, with no features and with `--features all`
- [ ] No spec change
