"""Checks the `accepted` verdict of every composition and definition in vectors/rocq.json with Rocq,
as spec/languages/rocq.md, Acceptance, says. Needs the release's `rocq` and `rocqchk` on the PATH:
python3 check_vectors.py"""

import base64, json, os, pathlib, re, shutil, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
vectors = json.loads((here / "../../vectors/rocq.json").read_text())["vectors"]
# Only the release's own libraries: no user-contrib from XDG_DATA_DIRS, ROCQPATH or COQPATH.
env = {"PATH": os.environ["PATH"], "HOME": tempfile.gettempdir(), "XDG_DATA_DIRS": "/nonexistent"}


def digest_hex(cid):
    raw = base64.b32decode(cid[1:].upper() + "=" * (-len(cid[1:]) % 8))
    return raw[-32:].hex()


def summary(text):
    """The sections of `rocqchk -o`'s context summary, each with the names it lists."""
    sections, current = {}, None
    for line in text.splitlines():
        if line.startswith("* "):
            head, _, rest = line[2:].partition(":")
            current = head.strip()
            sections.setdefault(current, [])
            if rest.strip() and rest.strip() != "<none>":
                sections[current].append(rest.strip())
        elif line.startswith("    ") and current:
            sections[current].append(line.strip())
    return sections


def check(files, open_holes):
    with tempfile.TemporaryDirectory() as root:
        for f in files:
            path = pathlib.Path(root) / f["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f["contents"])
        for f in files:
            run = subprocess.run(["rocq", "compile", "-Q", ".", "", f["path"]], cwd=root, env=env, capture_output=True, text=True)
            if run.returncode != 0:
                return False, f"{f['path']}: " + run.stderr.strip().splitlines()[-1]
        target = files[-1]["path"][: -len(".v")].replace("/", ".")
        run = subprocess.run(["rocqchk", "-silent", "-o", "-Q", ".", "", target], cwd=root, env=env, capture_output=True, text=True)
        if run.returncode != 0:
            return False, "rocqchk: " + run.stderr.strip()
        s = summary(run.stdout + run.stderr)
        allowed = {f"hole_sha256_{digest_hex(h)}" for h in open_holes}
        axioms = [a for a in s.get("Axioms", []) if a.rsplit(".", 1)[-1] not in allowed]
        theory = s.get("Theory", [])
        problems = axioms + [n for k in ("Constants/Inductives relying on type-in-type",
                                          "Constants/Inductives relying on unsafe (co)fixpoints",
                                          "Inductives whose positivity is assumed") for n in s.get(k, [])]
        if "Set is predicative" not in theory or "Rewrite rules are not allowed" not in theory:
            problems.append("theory: " + ", ".join(theory))
        return not problems, ", ".join(problems) or "clean"


if not shutil.which("rocq") or not shutil.which("rocqchk"):
    sys.exit("rocq and rocqchk must be on the PATH")
failures = 0
for v in vectors:
    if not v.get("files"):
        continue
    accepted, why = check(v["files"], v.get("open", []))
    ok = accepted == v["accepted"]
    failures += not ok
    print(("ok  " if ok else "FAIL"), v["name"], "-", "accepted" if accepted else "rejected", f"({why})")
sys.exit(1 if failures else 0)
