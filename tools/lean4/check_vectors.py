"""Checks the `accepted` verdict of every kernel composition and definition in vectors/lean4.json with Lean's
kernel, through Check.lean, each with the kernel of the release the vector names: once in a run of its own, and
once more in one `--many` run of all of its release's vectors, which must give each the same verdict. Needs each
release's toolchain in LEAN_TOOLCHAINS (elan's, ~/.elan/toolchains, by default), as elan names it:
python3 check_vectors.py"""

import json, os, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
toolchains = pathlib.Path(os.environ.get("LEAN_TOOLCHAINS", pathlib.Path.home() / ".elan/toolchains"))
file = json.loads((here / "../../vectors/lean4.json").read_text())
vectors = [v for v in file["compositions"] + file["definitions"] if v.get("export") is not None]
failures = 0


def lean(release):
    return str(toolchains / f"leanprover--lean4---v{release}" / "bin" / "lean")


with tempfile.TemporaryDirectory() as tmp:
    paths = {}
    for i, v in enumerate(vectors):
        path = pathlib.Path(tmp) / f"{i}.ndjson"
        path.write_text(v["export"])
        paths[i] = str(path)
        run = subprocess.run([lean(v["release"]), "--run", str(here / "Check.lean"), paths[i]], capture_output=True, text=True)
        accepted = run.stdout.startswith("accepted")
        ok = accepted == v["accepted"]
        failures += not ok
        print(("ok  " if ok else "FAIL"), v["release"], v["name"], "accepted" if accepted else "rejected")
    for release in sorted({v["release"] for v in vectors}):
        mine = [i for i, v in enumerate(vectors) if v["release"] == release]
        run = subprocess.run([lean(release), "--run", str(here / "Check.lean"), "--many", *(paths[i] for i in mine)],
                             capture_output=True, text=True)
        lines = [json.loads(line) for line in run.stdout.splitlines()]
        got = {line["export"]: line["verdict"] == "accepted" for line in lines}
        for i in mine:
            ok = got.get(paths[i]) == vectors[i]["accepted"]
            failures += not ok
            print(("ok  " if ok else "FAIL"), release, vectors[i]["name"], "in one run of", len(mine))
sys.exit(1 if failures else 0)
