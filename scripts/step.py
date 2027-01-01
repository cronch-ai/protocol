#!/usr/bin/env python3
"""The migration step between two releases, from what their vectors changed.

    python3 scripts/step.py v0.15.7 HEAD

prints the step as JSON: its kind and, per vector list, the entries added, removed and changed.
A user that stores protocol data runs the steps from the release its data is at to the release it
pins, in order. The kind says what such a step must do:

- empty: nothing stored changes. Entries added, or changes to lists nobody stores.
- recompose: only what the composer makes changed (the `export` or `module` of a composition), so
  every checker built with the composer is a new checker; no stored object changes.
- reencode: a stored object's bytes changed, or an entry was removed, so stored names change.

A reencode also names its `families`: the language families of the stored objects it changes, so
a user that keeps no object of those families can cross it as an empty step. An entry made from a
source file that itself changed (a Lean export under vectors/) is a new input, not a reencode of
what the old source made, so it names no family. "*" stands for an object whose family can't be
told: every family.
"""
import hashlib
import json
import pathlib
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent.parent / "vectors"))
import check  # noqa: E402

# The vector lists whose outputs a user stores: objects and their encoding, signatures and signed
# objects, and each language's objects and compositions. Not stored: messages and extensions
# (exchange, reuse, budget, deadline, jobs, execution, http, inclusion), which are sent, not kept.
STORED = {
    "cbor.json", "objects.json", "signatures.json", "signed-v1.json",
    "signed-v1-check-receipts.json", "signed-v1-check-runs.json", "signed-v1-tools.json",
    "lean4.json", "lean4-identity.json", "verus.json", "rocq.json", "dafny.json", "bend2.json",
}
# Fields that are the composer's output, not a stored object.
COMPOSED = {"export", "export_sha256", "module"}
# Prose about a vector, never stored.
PROSE = {"description", "comment"}
# Stored lists whose objects come from no kept source (a Lean export, a Verus crate, a Rocq or
# Dafny file), so a reencode of them can't be done by translating again: the step needs
# hand-written `old bytes -> new bytes` vectors, in `migrations/<from>-<to>/`.
UNSOURCED = {"cbor.json", "objects.json", "signatures.json", "signed-v1.json",
             "signed-v1-check-receipts.json", "signed-v1-check-runs.json", "signed-v1-tools.json"}
# How an entry is named across releases, per list; otherwise the first of KEYS it has.
NAMED_BY = {("lean4.json", "translations"): "export"}
KEYS = ("name", "description", "comment", "hex", "input")
# Where an unsourced list keeps an entry's object bytes.
OBJECT_BYTES = {"objects.json": "hex", "signatures.json": "definition"}
# Top-level fields of a language file made from a vectors source file.
MADE_FROM = {("lean4.json", "programs"): ["lean4/programs.ndjson"]}


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True)


def vectors(ref):
    files = git("ls-tree", "-r", "--name-only", ref, "vectors").stdout.split()
    return {f.removeprefix("vectors/"): json.loads(git("show", f"{ref}:{f}").stdout)
            for f in files if f.endswith(".json")}


def key(file, name, entry):
    field = NAMED_BY.get((file, name))
    if field is None and isinstance(entry, dict):
        field = next((k for k in KEYS if k in entry), None)
    value = entry.get(field) if field else entry
    return json.dumps(value, sort_keys=True)


def same_form(old, new):
    """`old` with its Lean `export` given as `export_sha256` when `new` gives only the hash, as the
    vectors do since 0.16.3, so an export compares by its hash, not by how it was written."""
    if not (isinstance(old, dict) and isinstance(new, dict)
            and "export" in old and "export_sha256" in new and "export" not in new):
        return old
    e = old["export"]
    old = {k: v for k, v in old.items() if k != "export"}
    old["export_sha256"] = hashlib.sha256(e.encode()).hexdigest() if isinstance(e, str) else e
    return old


def differs(old, new):
    """Whether `new`, a top-level field's value, changes what `old` held: a map that only gains
    keys keeps every entry it had (the lean4 programs library naming one more declaration), so
    it adds, like a list's new entry; anything else differs if it isn't equal."""
    if isinstance(old, dict) and isinstance(new, dict):
        return any(k not in new or differs(v, new[k]) for k, v in old.items())
    return old != new


def parts(doc):
    """A vector file's lists, and its other top-level fields as one entry named ""."""
    if isinstance(doc, list):
        return {"": doc}, {}
    lists = {k: v for k, v in doc.items() if isinstance(v, list)}
    return lists, {k: v for k, v in doc.items() if not isinstance(v, list)}


def diff(a, b):
    """Per list: entries added, removed, and the fields each changed entry changed."""
    out = {}
    for file in sorted(set(a) | set(b)):
        if file not in a:
            out[file] = {"added": "file"}
            continue
        if file not in b:
            out[file] = {"removed": "file"}
            continue
        (la, fa), (lb, fb) = parts(a[file]), parts(b[file])
        common = fa.keys() & fb.keys() - PROSE
        fields = sorted(k for k in common if differs(fa[k], fb[k]))
        grew = sorted(k for k in common if fa[k] != fb[k] and k not in fields)
        if fields or grew:
            out[f"{file}"] = {k: {"fields": v} for k, v in (("changed", fields), ("grew", grew)) if v}
        for name in sorted(set(la) | set(lb)):
            A = {key(file, name, e): e for e in la.get(name, [])}
            B = {key(file, name, e): e for e in lb.get(name, [])}
            changed = {}
            for k in A.keys() & B.keys():
                A[k] = same_form(A[k], B[k])
                if A[k] != B[k]:
                    if isinstance(A[k], dict) and isinstance(B[k], dict):
                        f = tuple(sorted(x for x in set(A[k]) | set(B[k])
                                         if x not in PROSE and A[k].get(x) != B[k].get(x)))
                    else:
                        f = ("",)
                    if f:
                        changed[f] = changed.get(f, 0) + 1
            entry = {"added": len(B.keys() - A.keys()), "removed": len(A.keys() - B.keys()),
                     "changed": {",".join(f): n for f, n in sorted(changed.items())}}
            entry = {k: v for k, v in entry.items() if v}
            if entry:
                out[f"{file}[{name}]"] = entry
    return out


def show(ref, path):
    return git("show", f"{ref}:vectors/{path}").stdout


def pool(docs):
    """Every object in the vectors, decoded, by content hash: whatever string decodes as one."""
    out = {}

    def walk(v):
        if isinstance(v, dict):
            for x in v.values():
                walk(x)
        elif isinstance(v, list):
            for x in v:
                walk(x)
        elif isinstance(v, str) and v[:1] == "a" and len(v) % 2 == 0:
            try:
                m = check.decode(bytes.fromhex(v))
            except (ValueError, check.Invalid):
                return
            if isinstance(m, dict) and isinstance(m.get("type"), str):
                out[check.content_hash(m)] = m

    walk(docs)
    return out


def family_of(m, objects, depth=4):
    """The name of the language family object `m` is in, or "*"."""
    if depth == 0 or not isinstance(m, dict):
        return "*"
    up = {"language_family": None, "language": "family", "goal": "language",
          "definition": "language", "tool": "language", "check_receipt": "goal",
          "check_run": "goal"}
    t = m.get("type")
    if t == "language_family":
        return m.get("name", "*")
    if t == "construction":
        found = {family_of(objects.get(h), objects, depth - 1) for h in check.links(m.get("term"))}
        return found.pop() if len(found) == 1 else "*"
    link = m.get(up.get(t) or "")
    if not isinstance(link, check.Link):
        return "*"
    return family_of(objects.get(link.hash), objects, depth - 1)


def families(a, b, source_changed):
    """The families of the stored objects that changed or went from `a` to `b` (see the top);
    `source_changed(path)` says whether the source file vectors/<path> changed."""
    objects = pool(a)
    out = set()

    for file in sorted(set(a) & STORED):
        if file not in b:
            out.add("*")
            continue
        (la, fa), (lb, fb) = parts(a[file]), parts(b[file])
        own = file.split(".")[0].split("-")[0]
        for field in sorted(fa.keys() & fb.keys() - PROSE):
            if differs(fa[field], fb[field]) and not all(
                    source_changed(p) for p in MADE_FROM.get((file, field), [None]) if p):
                out.add(own if file not in UNSOURCED else "*")
        for name in sorted(la):
            A = {key(file, name, e): e for e in la[name]}
            B = {key(file, name, e): e for e in lb.get(name, [])}
            for k, e in A.items():
                new = B.get(k)
                if new is not None:
                    old = same_form(e, new)
                    if old == new or (isinstance(old, dict) and not {
                            x for x in set(old) | set(new)
                            if x not in PROSE and old.get(x) != new.get(x)} - COMPOSED):
                        continue
                if file in UNSOURCED:
                    field = OBJECT_BYTES.get(file)
                    try:
                        m = check.decode(bytes.fromhex(e[field]))
                    except (KeyError, TypeError, ValueError, check.Invalid):
                        out.add("*")
                        continue
                    out.add(family_of(m, objects))
                    continue
                sources = ([e["export"]] if name == "translations" else
                           e.get("translations", []) if name == "compositions" else [])
                if not any(source_changed(p) for p in sources):
                    out.add(own)
    return sorted(out)


def kind(changes):
    result = "empty"
    for where, c in changes.items():
        file = where.split("[")[0]
        if file not in STORED:
            continue
        if c.get("removed") or "fields" in c.get("changed", {}):
            return "reencode"
        for fields, _ in c.get("changed", {}).items():
            if set(fields.split(",")) - COMPOSED:
                return "reencode"
            result = "recompose"
    return result


def hand_written(changes):
    """The unsourced lists a reencode changes: each needs hand-written vectors in the step."""
    return sorted(w for w, c in changes.items() if w.split("[")[0] in UNSOURCED
                  and (c.get("removed") or c.get("changed")))


def step(a, b):
    va, vb = vectors(a), vectors(b)
    changes = diff(va, vb)
    out = {"kind": kind(changes)}
    if out["kind"] == "reencode":
        out["families"] = families(va, vb, lambda p: show(a, p) != show(b, p))
        out["hand_written"] = hand_written(changes)
    out["changes"] = changes
    return out


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: step.py <from ref> <to ref>")
    print(json.dumps(step(*sys.argv[1:]), indent=2))
