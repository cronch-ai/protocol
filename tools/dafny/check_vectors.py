"""Checks the `accepted` verdict of every module in vectors/dafny.json with Dafny: a module is
accepted if `dafny verify` succeeds and `dafny audit` finds nothing but the `{:axiom}` of an open
hole. Needs the release in tools/dafny/version as `dafny` on the PATH: python3 check_vectors.py"""

import json, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
vectors = json.loads((here / "../../vectors/dafny.json").read_text())["vectors"]


def allowed(finding, has_open_holes):
    return has_open_holes and "hole_sha256_" in finding and "{:axiom}" in finding


failures = 0
with tempfile.TemporaryDirectory() as tmp:
    path = pathlib.Path(tmp) / "M.dfy"
    for v in vectors:
        if "accepted" not in v:
            continue
        path.write_text(v["module"])
        verify = subprocess.run(["dafny", "verify", str(path)], capture_output=True, text=True)
        audit = subprocess.run(["dafny", "audit", str(path)], capture_output=True, text=True)
        findings = [line for line in audit.stdout.splitlines() if "Possible mitigation" in line]
        has_open_holes = bool(v.get("open"))
        accepted = (
            verify.returncode == 0
            and audit.returncode == 0
            and all(allowed(f, has_open_holes) for f in findings)
        )
        ok = accepted == v["accepted"]
        failures += not ok
        print(("ok  " if ok else "FAIL"), v["name"], "accepted" if accepted else "rejected")
        if not accepted or not ok:
            print(verify.stdout + verify.stderr + audit.stdout + audit.stderr)
sys.exit(1 if failures else 0)
