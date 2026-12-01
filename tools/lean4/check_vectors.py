"""Checks the `accepted` verdict of every kernel composition in vectors/lean4.json with Lean's
kernel, through Check.lean. Needs the release's `lean` on the PATH: python3 check_vectors.py"""

import json, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
vectors = json.loads((here / "../../vectors/lean4.json").read_text())["compositions"]
failures = 0
with tempfile.TemporaryDirectory() as tmp:
    for v in vectors:
        if v.get("export") is None:
            continue
        path = pathlib.Path(tmp) / "export.ndjson"
        path.write_text(v["export"])
        run = subprocess.run(["lean", "--run", str(here / "Check.lean"), str(path)], capture_output=True, text=True)
        accepted = run.stdout.startswith("accepted")
        ok = accepted == v["accepted"]
        failures += not ok
        print(("ok  " if ok else "FAIL"), v["name"], "accepted" if accepted else "rejected")
sys.exit(1 if failures else 0)
