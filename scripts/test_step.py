"""step.py's kinds: synthetic cases, and the committed steps of 0.15.0 to 0.16.3."""
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from step import diff, hand_written, kind  # noqa: E402

old = {"objects.json": {"vectors": [{"name": "a", "hex": "01"}]},
       "lean4.json": {"compositions": [{"name": "p", "export": "x", "goal": "g"}]},
       "exchange-v1.json": {"vectors": [{"name": "e", "hex": "01"}]}}


def with_(file, lst, entry, extra=None):
    new = json.loads(json.dumps(old))
    new[file][lst] = [entry] + (extra or [])
    return new


cases = [
    ("nothing", old, "empty"),
    ("an entry added", with_("objects.json", "vectors", {"name": "a", "hex": "01"},
                             [{"name": "b", "hex": "02"}]), "empty"),
    ("a list nobody stores changed", with_("exchange-v1.json", "vectors", {"name": "e", "hex": "02"}),
     "empty"),
    ("only a description changed", with_("objects.json", "vectors",
                                        {"name": "a", "hex": "01", "description": "now"}), "empty"),
    ("a composition's export changed", with_("lean4.json", "compositions",
                                             {"name": "p", "export": "y", "goal": "g"}), "recompose"),
    ("a composition's goal changed", with_("lean4.json", "compositions",
                                           {"name": "p", "export": "y", "goal": "h"}), "reencode"),
    ("an object's bytes changed", with_("objects.json", "vectors", {"name": "a", "hex": "02"}),
     "reencode"),
    ("an object removed", with_("objects.json", "vectors", {"name": "b", "hex": "02"}), "reencode"),
    # Since 0.16.3 the vectors give an export's SHA-256, not its text: sha256("x") is 2d71...a881.
    ("an export given by its hash", with_("lean4.json", "compositions", {
        "name": "p", "goal": "g",
        "export_sha256": "2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881"}),
     "empty"),
    ("an export given by another hash", with_("lean4.json", "compositions", {
        "name": "p", "goal": "g", "export_sha256": "00" * 32}), "recompose"),
]
for what, new, want in cases:
    got = kind(diff(old, new))
    assert got == want, f"{what}: {got}, want {want}"

assert hand_written(diff(old, cases[6][1])) == ["objects.json[vectors]"]
assert hand_written(diff(old, cases[5][1])) == []

# The committed steps, as platform docs/2026-12-17-one-protocol-version.md tabulates them.
want = {"0.15.0-0.15.1": "empty", "0.15.1-0.15.2": "reencode", "0.15.2-0.15.3": "recompose",
        "0.15.3-0.15.4": "empty", "0.15.4-0.15.5": "empty", "0.15.5-0.15.6": "empty",
        "0.15.6-0.15.7": "empty", "0.15.7-0.16.0": "reencode",
        "0.16.0-0.16.1": "empty", "0.16.1-0.16.2": "empty",
        "0.16.2-0.16.3": "empty"}
steps = pathlib.Path(__file__).parent.parent / "migrations"
for name, k in want.items():
    step = json.loads((steps / f"{name}.json").read_text())
    assert step["kind"] == k, f"{name}: {step['kind']}, want {k}"
    assert step["kind"] == kind(step["changes"]), name
print(f"{len(cases)} cases, {len(want)} committed steps: ok")
