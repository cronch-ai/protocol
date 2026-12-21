#!/usr/bin/env python3
"""Checks that the repository holds what scripts/release.sh writes, so no release skips it.

    python3 scripts/check_release.py

Needs the release tags (a full clone). Fails, saying why, unless:

- one version: rust/Cargo.toml's workspace version is the version of every workspace crate in
  rust/Cargo.lock, of js/package.json and of js/package-lock.json;
- a version not yet released (no tag v<version>) is above the last release;
- the steps are the releases' steps: for each two releases in a row, A then B, from 0.15.0 on (B
  is the workspace version when it isn't released yet, read at HEAD), migrations/A-B.json is
  exactly what `scripts/step.py vA vB` prints, and there is no other step file;
- a step with `hand_written` lists has their vectors in migrations/A-B/.

A version bump made by hand, or a step written before other changes to the vectors landed, fails.
"""
import json
import pathlib
import re
import subprocess
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from step import step  # noqa: E402

ROOT = pathlib.Path(__file__).parent.parent
FIRST = (0, 15, 0)  # the first release with a step from the one before it


def parse(version):
    return tuple(int(x) for x in version.split("."))


def released():
    tags = subprocess.run(["git", "tag", "--list", "v*"], cwd=ROOT, capture_output=True,
                          text=True, check=True).stdout.split()
    return sorted(parse(t[1:]) for t in tags if re.fullmatch(r"v\d+\.\d+\.\d+", t))


def show(v):
    return ".".join(map(str, v))


def problems():
    cargo = tomllib.loads((ROOT / "rust/Cargo.toml").read_text())
    version = cargo["workspace"]["package"]["version"]
    out = []

    # One version.
    lock = tomllib.loads((ROOT / "rust/Cargo.lock").read_text())
    for p in lock["package"]:
        if "source" not in p and p["version"] != version:
            out.append(f"rust/Cargo.lock: {p['name']} is {p['version']}, the workspace is {version}")
    package = json.loads((ROOT / "js/package.json").read_text())
    if package["version"] != version:
        out.append(f"js/package.json is {package['version']}, the workspace is {version}")
    if (ROOT / "js/package-lock.json").exists():
        pl = json.loads((ROOT / "js/package-lock.json").read_text())
        for where, v in (("version", pl["version"]),
                         ('packages[""].version', pl["packages"][""]["version"])):
            if v != version:
                out.append(f"js/package-lock.json {where} is {v}, the workspace is {version}")

    # The releases in order, then the unreleased version.
    releases = [v for v in released() if v >= FIRST]
    refs = {v: f"v{show(v)}" for v in releases}
    if parse(version) not in refs:
        if releases and parse(version) <= releases[-1]:
            out.append(f"version {version} is not above the last release, {show(releases[-1])}")
            return out
        releases.append(parse(version))
        refs[parse(version)] = "HEAD"

    # The steps.
    want = set()
    for a, b in zip(releases, releases[1:]):
        name = f"{show(a)}-{show(b)}"
        want.add(f"{name}.json")
        path = ROOT / "migrations" / f"{name}.json"
        computed = json.dumps(step(refs[a], refs[b]), indent=2) + "\n"
        if not path.exists():
            out.append(f"migrations/{name}.json is missing; scripts/release.sh writes it")
            continue
        if path.read_text() != computed:
            out.append(f"migrations/{name}.json is not `scripts/step.py {refs[a]} {refs[b]}`; "
                       "run that and commit what it prints")
        if json.loads(computed).get("hand_written") and not list((ROOT / "migrations" / name).glob("*.json")):
            out.append(f"migrations/{name}/ has no hand-written vectors for "
                       f"{', '.join(json.loads(computed)['hand_written'])}")
    for path in sorted((ROOT / "migrations").glob("*.json")):
        if path.name not in want:
            out.append(f"{path.relative_to(ROOT)} is no step between two releases in a row")
    return out


if __name__ == "__main__":
    found = problems()
    for p in found:
        print(p, file=sys.stderr)
    if found:
        sys.exit("Prepare a release with scripts/release.sh <version>.")
    print("the release files are what scripts/release.sh writes")
