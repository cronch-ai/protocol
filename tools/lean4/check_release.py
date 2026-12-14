"""Checks whether a candidate release R of Lean can join a version of lean4 as a kernel
(spec/languages/lean4.md, Section 2), by comparing it with a release the version already lists.

    NODE_PATH=$(scripts/install-nanoda.sh) python3 tools/lean4/check_release.py --version 1 \
        --listed $(scripts/install-lean.sh 4.35.0) --candidate $(scripts/install-lean.sh 4.37.0-rc1) \
        [--export extra.ndjson ...] [--reviewed]

The built-in comparison needs cargo.

Three checks, then one outcome:
1. Built-ins: R's export of the built-ins translates to the version's built-in table.
2. Verdicts: every export (the lean4 vectors, plus each --export) gets the same verdict from the
   listed kernel and R's kernel. nanoda, an independent kernel, runs on each too.
3. Kernel source: R's src/kernel against the listed release's. A change can't be judged by a
   script, so each change to the type checker needs a vector (an --export, then in vectors/lean4.json),
   and --reviewed says that's done.

Exit status: 0 join, 1 review the kernel diff or a nanoda disagreement, 2 new version, 3 soundness stop, 4 a tool failed.
"""

import argparse, json, pathlib, re, subprocess, sys, tempfile
from dataclasses import dataclass

here = pathlib.Path(__file__).resolve().parent
root = here.parent.parent

JOIN, REVIEW, NEW_VERSION, STOP, FAILED = 0, 1, 2, 3, 4
OUTCOMES = {
    JOIN: "join: R may be added to the version's releases",
    REVIEW: "review: src/kernel changed (add a vector for each type-checker change, then pass --reviewed),"
    " or nanoda and the listed kernel disagree (a judge or the vector is wrong)",
    NEW_VERSION: "new version: R needs a new version of lean4, with sign-off",
    STOP: "soundness stop: R's kernel refuses what the listed kernel accepts; re-check what it accepted",
    FAILED: "failed: a kernel gave no verdict, so nothing can be concluded",
}


@dataclass
class Row:
    name: str
    listed: str  # "accepted", "rejected" or "error"
    candidate: str
    nanoda: str


def compare(listed: str, candidate: str) -> str:
    """How R's verdict on one export relates to the listed kernel's."""
    if "error" in (listed, candidate):
        return "error"
    if listed == candidate:
        return "same"
    return "accepts more" if candidate == "accepted" else "accepts less"


def decide(builtins_differ: list, rows: list, kernel_changed: bool, reviewed: bool) -> int:
    """The outcome, worst first: a kernel that accepts less is unsound for this version whatever
    else holds; one that accepts more, or translates a built-in differently, is another version."""
    kinds = {compare(r.listed, r.candidate) for r in rows} | {"error" for r in rows if r.nanoda == "error"}
    if "error" in kinds:
        return FAILED
    if "accepts less" in kinds:
        return STOP
    if "accepts more" in kinds or builtins_differ:
        return NEW_VERSION
    if (kernel_changed and not reviewed) or any(r.nanoda != r.listed for r in rows):
        return REVIEW
    return JOIN


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def verdict(stdout: str) -> str:
    return "accepted" if stdout.startswith("accepted") else "rejected" if stdout.startswith("rejected") else "error"


def lean_verdicts(toolchain: pathlib.Path, exports: list) -> list:
    return [verdict(run([toolchain / "bin" / "lean", "--run", here / "Check.lean", p]).stdout) for p in exports]


def nanoda_verdicts(exports: list) -> list:
    out = run(["node", here / "nanoda.mjs", *exports]).stdout.splitlines()
    return [verdict(line) for line in out] if len(out) == len(exports) else ["error"] * len(exports)


def commit(toolchain: pathlib.Path) -> str:
    # `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7..., Release)`
    return re.search(r"commit ([0-9a-f]{40})", run([toolchain / "bin" / "lean", "--version"]).stdout).group(1)


def kernel_diff(listed: str, candidate: str, tmp: pathlib.Path) -> str:
    """`git diff --stat` of src/kernel between two commits of leanprover/lean4."""
    repo = tmp / "lean4"
    git = lambda *a: run(["git", "-C", repo, *a], check=True).stdout
    run(["git", "init", "-q", repo], check=True)
    git("fetch", "-q", "--depth", "1", "--filter=blob:none", "https://github.com/leanprover/lean4", listed, candidate)
    return git("diff", "--stat", listed, candidate, "--", "src/kernel")


def builtins_differ(toolchain: pathlib.Path, version: str, tmp: pathlib.Path) -> list:
    """The built-ins whose translation from R's prelude differs from the version's table. The names
    are the ones vectors/lean4/Tests.lean exports, from an empty module so only the prelude is in it."""
    names = re.search(r"leanexport Tests -- (.*?) > builtins\.ndjson", (root / "vectors/lean4/Tests.lean").read_text()).group(1)
    mod = tmp / "builtins"
    mod.mkdir()
    (mod / "Empty.lean").write_text("")
    bin = toolchain / "bin"
    run([bin / "lean", "-o", "Empty.olean", "Empty.lean"], cwd=mod, check=True)
    env = {"PATH": f"{bin}:/usr/bin:/bin", "LEAN_PATH": f".:{toolchain / 'lib/lean'}"}
    export = run([bin / "leanexport", "Empty", "--", *names.split()], cwd=mod, env=env, check=True).stdout
    (mod / "builtins.ndjson").write_text(export)
    out = run(["cargo", "run", "-q", "--example", "lean4_builtins", "--features", "lean4", "--",
               mod / "builtins.ndjson", version], cwd=root / "rust/cronch-protocol")
    if out.returncode not in (0, 1):
        raise RuntimeError(out.stderr)
    return [line.split(" ", 1)[1] for line in out.stdout.splitlines() if not line.startswith("same ")]


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--version", default="1", help="the number N of the version, lean4, version N")
    p.add_argument("--listed", type=pathlib.Path, required=True)
    p.add_argument("--candidate", type=pathlib.Path, required=True)
    p.add_argument("--export", type=pathlib.Path, action="append", default=[])
    p.add_argument("--reviewed", action="store_true")
    a = p.parse_args()

    vectors = json.loads((root / "vectors/lean4.json").read_text())
    named = [(v["name"], v["export"]) for v in vectors["compositions"] + vectors["definitions"] if v.get("export")]
    with tempfile.TemporaryDirectory() as t:
        tmp = pathlib.Path(t)
        exports = []
        for i, (name, text) in enumerate(named):
            path = tmp / f"vector{i}.ndjson"
            path.write_text(text)
            exports.append((name, path))
        exports += [(str(e), e.resolve()) for e in a.export]
        paths = [p for _, p in exports]
        rows = [Row(n, l, c, d) for (n, _), l, c, d in
                zip(exports, lean_verdicts(a.listed, paths), lean_verdicts(a.candidate, paths), nanoda_verdicts(paths))]
        differ = builtins_differ(a.candidate, a.version, tmp)
        diff = kernel_diff(commit(a.listed), commit(a.candidate), tmp)

    print("1. Built-ins that differ from the table of version", a.version + ":", ", ".join(differ) or "none")
    print("2. Verdicts (listed / candidate / nanoda):")
    for r in rows:
        print(f"   {compare(r.listed, r.candidate):13} {r.listed:9} {r.candidate:9} {r.nanoda:9} {r.name}")
    print("3. src/kernel:", "unchanged" if not diff else "\n" + diff)
    outcome = decide(differ, rows, bool(diff), a.reviewed)
    print(OUTCOMES[outcome])
    sys.exit(outcome)


if __name__ == "__main__":
    main()
