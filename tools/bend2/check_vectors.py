"""Checks the `accepted` verdict of every module in vectors/bend2.json with Bend
(spec/languages/bend2.md, Section 5): a module with no open cited goal is accepted if
`bend M.bend --verdict` exits 0 and prints exactly `ALL PROOFS CHECK`; one with k open cited goals
if `bend M.bend --check-only` exits 1 and prints exactly the message for k TODOs. Needs the release
in tools/bend2/version as `bend` on the PATH, and Lean 4.34.0 for `--verdict`:
python3 check_vectors.py"""

import hashlib, json, os, pathlib, shutil, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
data = json.loads((here / "../../vectors/bend2.json").read_text())
version = (here / "version").read_text().strip()
env = dict(os.environ, BEND_NO_TELEMETRY="1")

out = subprocess.run(["bend", "version"], capture_output=True, text=True, env=env).stdout.strip()
if out != f"bend {version}":
    sys.exit(f"bend {version} is needed, found: {out}")
base = pathlib.Path(shutil.which("bend")).resolve().parent.parent / "bend2" / "base.bend"
base_hash = hashlib.sha256(base.read_bytes()).hexdigest()
if base_hash.encode().hex() not in data["language"]:
    sys.exit(f"the installed base.bend, {base_hash}, isn't the prelude of the vectors' language")


def accepted(module, holes, directory):
    path = directory / "M.bend"
    path.write_text(module)
    flag = "--check-only" if holes else "--verdict"
    run = subprocess.run(["bend", "M.bend", flag], cwd=directory, capture_output=True, text=True, env=env)
    if not holes:
        return run.returncode == 0 and run.stdout == "ALL PROOFS CHECK\n" and run.stderr == "", run
    todos = "1 TODO" if holes == 1 else f"{holes} TODOs"
    expected = f"SOME PROOFS FAIL\nError: {todos} found.\nThe code is incomplete, and not a valid proof yet.\n"
    return run.returncode == 1 and run.stdout == "" and run.stderr == expected, run


failures = 0
for v in data["vectors"]:
    if "accepted" not in v:
        continue
    with tempfile.TemporaryDirectory() as tmp:
        ok_, run = accepted(v["module"], len(v.get("open", [])), pathlib.Path(tmp))
    ok = ok_ == v["accepted"]
    failures += not ok
    print(("ok  " if ok else "FAIL"), v["name"], "accepted" if ok_ else "rejected")
    if not ok:
        print(run.stdout + run.stderr)
sys.exit(1 if failures else 0)
