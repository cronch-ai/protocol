"""step.py's kinds and families: synthetic cases, and the committed steps of 0.15.0 to 0.16.4."""
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from step import diff, families, hand_written, kind  # noqa: E402

sys.path.insert(0, str(pathlib.Path(__file__).parent.parent / "vectors"))
from check import Link, content_hash, encode  # noqa: E402

old = {"objects.json": {"vectors": [{"name": "a", "hex": "01"}]},
       "lean4.json": {"compositions": [{"name": "p", "export": "x", "goal": "g"}],
                      "programs": {"library": {"Data": ["member", "h", 0]}}},
       "exchange-v1.json": {"vectors": [{"name": "e", "hex": "01"}]}}


def with_field(file, field, value):
    new = json.loads(json.dumps(old))
    new[file][field] = value
    return new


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
    ("the programs library names one more declaration", with_field("lean4.json", "programs", {
        "library": {"Data": ["member", "h", 0], "Eq.refl": ["member", "e", 1]}}), "empty"),
    ("the programs library gains a list", with_field("lean4.json", "programs", {
        "library": {"Data": ["member", "h", 0]}, "machines": []}), "empty"),
    ("a programs library reference changed", with_field("lean4.json", "programs", {
        "library": {"Data": ["member", "h2", 0]}}), "reencode"),
    ("a programs library name removed", with_field("lean4.json", "programs", {"library": {}}),
     "reencode"),
]
for what, new, want in cases:
    got = kind(diff(old, new))
    assert got == want, f"{what}: {got}, want {want}"

assert hand_written(diff(old, cases[6][1])) == ["objects.json[vectors]"]
assert hand_written(diff(old, cases[5][1])) == []

# Families: a family "fx", its language, and a goal in it whose spec changes.
fx = {"type": "language_family", "name": "fx", "forms": ""}
lang = {"type": "language", "family": Link(content_hash(fx)), "prelude": {"type": "fx/prelude"}}
def goal(text):
    return {"type": "goal", "language": Link(content_hash(lang)), "spec": {"type": "t", "text": text}}
pool_ = [{"name": "fx", "hex": encode(fx).hex()}, {"name": "lang", "hex": encode(lang).hex()}]
a = {"objects.json": {"vectors": pool_ + [{"name": "g", "hex": encode(goal("1")).hex()}]},
     "lean4.json": {"translations": [{"export": "lean4/p.ndjson", "objects": ["o"]}]}}
def changed(file, lst, entry):
    b = json.loads(json.dumps(a))
    b[file][lst] = [e for e in b[file][lst] if e.get("name") not in ("g",) and "export" not in e]
    b[file][lst].append(entry)
    return b
fam = [
    ("a goal in fx changed", changed("objects.json", "vectors", {"name": "g", "hex": encode(goal("2")).hex()}),
     False, ["fx"]),
    ("a Lean translation changed, its source didn't", changed(
        "lean4.json", "translations", {"export": "lean4/p.ndjson", "objects": ["o2"]}), False, ["lean4"]),
    ("a Lean translation changed with its source", changed(
        "lean4.json", "translations", {"export": "lean4/p.ndjson", "objects": ["o2"]}), True, []),
    ("nothing changed", a, False, []),
]
for what, b, src, want in fam:
    got = families(a, b, lambda p: src)
    assert got == want, f"{what}: {got}, want {want}"
# A goal whose language isn't among the vectors' objects is in a family nobody can tell.
stray = {"objects.json": {"vectors": [{"name": "g", "hex": encode(goal("1")).hex()}]}}
assert families(stray, {"objects.json": {"vectors": []}}, lambda p: False) == ["*"]

# The committed steps, as platform docs/2026-12-17-one-protocol-version.md tabulates them.
want = {"0.15.0-0.15.1": "empty", "0.15.1-0.15.2": "reencode", "0.15.2-0.15.3": "recompose",
        "0.15.3-0.15.4": "empty", "0.15.4-0.15.5": "empty", "0.15.5-0.15.6": "empty",
        "0.15.6-0.15.7": "empty", "0.15.7-0.16.0": "reencode",
        "0.16.0-0.16.1": "empty", "0.16.1-0.16.2": "empty",
        "0.16.2-0.16.3": "empty", "0.16.3-0.16.4": "empty"}
steps = pathlib.Path(__file__).parent.parent / "migrations"
for name, k in want.items():
    step = json.loads((steps / f"{name}.json").read_text())
    assert step["kind"] == k, f"{name}: {step['kind']}, want {k}"
    assert step["kind"] == kind(step["changes"]), name
print(f"{len(cases) + len(fam) + 1} cases, {len(want)} committed steps: ok")
