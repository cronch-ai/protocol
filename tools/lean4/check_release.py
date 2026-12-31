"""Reports where a candidate release R of Lean disagrees with a listed release (spec/languages/lean4.md,
Section 2). Each release is a checker; R's language is computed from its export of the built-ins.

    NODE_PATH=$(scripts/install-nanoda.sh) python3 tools/lean4/check_release.py \
        --listed $(scripts/install-lean.sh 4.35.0) --candidate $(scripts/install-lean.sh 4.37.0-rc1) \
        [--export extra.ndjson ...] [--reviewed]

The built-in comparison needs cargo.

Four checks, then one outcome:
1. Languages: each release's export of the built-ins gives its language. A built-in that translates
   differently gives R a language of its own; that is reported, not refused.
2. Verdicts: every export (the lean4 vectors, plus each --export) under the listed kernel and R's
   kernel. nanoda, an independent kernel, runs on each too.
3. Kernel source: R's src/kernel against the listed release's. A change can't be judged by a
   script, so each change to the type checker needs a vector (an --export, then in vectors/lean4.json),
   and --reviewed says that's done.
4. Fields: what each field of R's exports holds, by R's own structures (Fields.lean), against Appendix A of
   spec/languages/lean4-facts.md and src/lean4/fields.rs. A field that isn't there needs a row in both.

Exit status: 0 agree, 1 review the kernel diff, a nanoda disagreement or a new field, 2 the two kernels disagree, 4 a tool failed.
"""

import argparse, pathlib, re, subprocess, sys, tempfile
from dataclasses import dataclass

import exports as vector_exports

here = pathlib.Path(__file__).resolve().parent
root = here.parent.parent

AGREE, REVIEW, DISAGREE, FAILED = 0, 1, 2, 4
OUTCOMES = {
    AGREE: "agree: R's kernel gives the listed kernel's verdicts",
    REVIEW: "review: src/kernel changed (add a vector for each type-checker change, then pass --reviewed),"
    " nanoda and the listed kernel disagree (a judge or the vector is wrong), or a field isn't in the table",
    DISAGREE: "disagree: the two kernels are two checkers that disagree on the exports above; a reader's"
    " trust decides between them",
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


def decide(rows: list, kernel_changed: bool, reviewed: bool, new_fields: tuple = ()) -> int:
    """The outcome, worst first. Languages don't enter it: a release whose built-ins differ has a
    language of its own, computed, with nothing to decide."""
    kinds = {compare(r.listed, r.candidate) for r in rows} | {"error" for r in rows if r.nanoda == "error"}
    if "error" in kinds:
        return FAILED
    if kinds & {"accepts more", "accepts less"}:
        return DISAGREE
    if (kernel_changed and not reviewed) or new_fields or any(r.nanoda != r.listed for r in rows):
        return REVIEW
    return AGREE


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def verdict(stdout: str) -> str:
    return "accepted" if stdout.startswith("accepted") else "rejected" if stdout.startswith("rejected") else "error"


def lean_verdicts(toolchain: pathlib.Path, exports: list) -> list:
    return [verdict(run([toolchain / "bin" / "lean", "--run", here / "Check.lean", p]).stdout) for p in exports]


def nanoda_verdicts(exports: list) -> list:
    out = run(["node", here / "nanoda.mts", *exports]).stdout.splitlines()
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


def builtins_export(toolchain: pathlib.Path, names: list, mod: pathlib.Path) -> pathlib.Path:
    """The release's export of the built-ins, from an empty module so only the prelude is in it."""
    mod.mkdir()
    (mod / "Empty.lean").write_text("")
    bin = toolchain / "bin"
    run([bin / "lean", "-o", "Empty.olean", "Empty.lean"], cwd=mod, check=True)
    env = {"PATH": f"{bin}:/usr/bin:/bin", "LEAN_PATH": f".:{toolchain / 'lib/lean'}"}
    (mod / "builtins.ndjson").write_text(run([bin / "leanexport", "Empty", "--", *names], cwd=mod, env=env, check=True).stdout)
    return mod / "builtins.ndjson"


def unlisted_fields(printed: str, table: str) -> list:
    """The lines "record.field Kind" of a release's fields that Appendix A doesn't have the same."""
    rows = dict(re.findall(r"^\| `([^`]+)` \| (\w+) \|$", table[table.index("## Appendix A."):], re.M))
    return [line for line in printed.splitlines() if rows.get(line.split()[0]) != line.split()[1]]


def new_fields(toolchain: pathlib.Path) -> list:
    printed = run([toolchain / "bin" / "lean", here / "Fields.lean"], check=True).stdout
    return unlisted_fields(printed, (root / "spec/languages/lean4-facts.md").read_text())


def languages(listed: pathlib.Path, candidate: pathlib.Path, tmp: pathlib.Path) -> tuple:
    """Each release's language, and the built-ins whose translation differs. The names are the
    ones vectors/lean4/Tests.lean exports."""
    names = re.search(r"leanexport Tests -- (.*?) > builtins\.ndjson", (root / "vectors/lean4/Tests.lean").read_text()).group(1).split()
    a, b = builtins_export(listed, names, tmp / "listed"), builtins_export(candidate, names, tmp / "candidate")
    out = run(["cargo", "run", "-q", "--example", "lean4_builtins", "--features", "lean4", "--", a, b],
              cwd=root / "rust/cronch-protocol")
    if out.returncode not in (0, 1):
        raise RuntimeError(out.stderr)
    lines = out.stdout.splitlines()
    langs = [l.split(" ", 1)[1] for l in lines if l.startswith("language ")]
    return langs, [l.split(" ", 1)[1] for l in lines if l.startswith("differs ")]


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--listed", type=pathlib.Path, required=True)
    p.add_argument("--candidate", type=pathlib.Path, required=True)
    p.add_argument("--export", type=pathlib.Path, action="append", default=[])
    p.add_argument("--reviewed", action="store_true")
    a = p.parse_args()

    with tempfile.TemporaryDirectory() as t:
        tmp = pathlib.Path(t)
        (tmp / "vectors").mkdir()
        exports = [(v["name"], path) for v, path in vector_exports.write(tmp / "vectors")]
        exports += [(str(e), e.resolve()) for e in a.export]
        paths = [p for _, p in exports]
        rows = [Row(n, l, c, d) for (n, _), l, c, d in
                zip(exports, lean_verdicts(a.listed, paths), lean_verdicts(a.candidate, paths), nanoda_verdicts(paths))]
        (listed_language, candidate_language), differ = languages(a.listed, a.candidate, tmp)
        fields = new_fields(a.candidate)
        diff = kernel_diff(commit(a.listed), commit(a.candidate), tmp)

    print("1. Languages: listed", listed_language + ", candidate", candidate_language,
          "(the same)" if listed_language == candidate_language else "(built-ins that differ: " + ", ".join(differ) + ")")
    print("2. Verdicts (listed / candidate / nanoda):")
    for r in rows:
        print(f"   {compare(r.listed, r.candidate):13} {r.listed:9} {r.candidate:9} {r.nanoda:9} {r.name}")
    print("3. src/kernel:", "unchanged" if not diff else "\n" + diff)
    print("4. Fields:", "every one is in the table" if not fields else "not in the table: " + ", ".join(fields))
    outcome = decide(rows, bool(diff), a.reviewed, tuple(fields))
    print(OUTCOMES[outcome])
    sys.exit(outcome)


if __name__ == "__main__":
    main()
