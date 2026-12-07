"""Checks the `accepted` verdict of every kernel composition and definition in vectors/lean4.json with Lean's
kernel, through Check.lean, each with the kernel of the release the vector names. Needs each release's toolchain
in LEAN_TOOLCHAINS (elan's, ~/.elan/toolchains, by default), as elan names it: python3 check_vectors.py"""

import json, os, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
toolchains = pathlib.Path(os.environ.get("LEAN_TOOLCHAINS", pathlib.Path.home() / ".elan/toolchains"))
file = json.loads((here / "../../vectors/lean4.json").read_text())
vectors = file["compositions"] + file["definitions"]
failures = 0
with tempfile.TemporaryDirectory() as tmp:
    for v in vectors:
        if v.get("export") is None:
            continue
        path = pathlib.Path(tmp) / "export.ndjson"
        path.write_text(v["export"])
        lean = toolchains / f"leanprover--lean4---v{v['release']}" / "bin" / "lean"
        run = subprocess.run([str(lean), "--run", str(here / "Check.lean"), str(path)], capture_output=True, text=True)
        accepted = run.stdout.startswith("accepted")
        ok = accepted == v["accepted"]
        failures += not ok
        print(("ok  " if ok else "FAIL"), v["release"], v["name"], "accepted" if accepted else "rejected")
sys.exit(1 if failures else 0)
