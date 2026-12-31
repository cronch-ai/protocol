"""The design of ../2026-12-31-facts-lean-states.md, run on Lean 4.38's own export.

    LEAN=<toolchain of 4.38.0-rc2> python3 model.py

It is vectors/check.py with the changes below, made in memory."""

import json, os, pathlib, re, subprocess, tempfile, types

here = pathlib.Path(__file__).resolve().parent
root = here.parent.parent
lean = pathlib.Path(os.environ["LEAN"]) / "bin"
env = os.environ | {"PATH": f"{lean}:{os.environ['PATH']}"}


# What each field of an export holds, from Lean: "types.numParams" -> "Nat".
kinds = dict(line.split() for line in subprocess.run(
    [lean / "lean", here / "Kinds.lean"], check=True, capture_output=True, text=True, env=env).stdout.splitlines())

ADDED = '''
LEAN_STATED = {"types": {"isRec", "isReflexive"}}  # no longer in the shape: facts, like any other


def lean_stated(record, v):
    """The fields of a record that the form has no place for."""
    known = (LEAN_BLOCK.get(record) or LEAN_DECLARATIONS[record]).split()
    return {f: x for f, x in v.items() if f not in known or f in LEAN_STATED.get(record, ())}


def lean_fact(t, path, v):
    """A field's value as a fact. `t` is the table that its names, levels and expressions go in."""
    if isinstance(v, bool):
        return int(v)
    if isinstance(v, str):
        return v
    if isinstance(v, list):
        return ["list", [lean_fact(t, path, x) for x in v]]
    if isinstance(v, dict):
        return ["map", {f: lean_fact(t, f"{path}.{f}", v[f]) for f in sorted(v)}]
    kind = KINDS.get(path) if isinstance(v, int) else None
    if kind == "Nat":
        return ["nat", v]
    if kind == "Name":
        return ["name", t.resolve(t.names[v])]
    if kind == "Level":
        return ["level", t.add(t.exprs, t.expr_at, ["sort", t.level(v)])]
    if kind == "Expr":
        return ["expr", t.expr(v)]
    raise Invalid(f"{path} is {v!r}, and nothing says what that is")


def lean_facts(t, members):
    """The facts of each member: (its record, its universe parameters, its fields)."""
    out = []
    for record, uparams, v in members:
        t.part(uparams)
        stated = lean_stated(record, v)
        out.append({f: lean_fact(t, f"{record}.{f}", stated[f]) for f in sorted(stated)})
    return out


def lean_fact_map(facts, change):
    """The facts with `change(tag, value)` made to each tagged value, in order."""
    def go(v):
        if not isinstance(v, list):
            return v
        if v[0] == "list":
            return ["list", [go(x) for x in v[1]]]
        if v[0] == "map":
            return ["map", {f: go(v[1][f]) for f in sorted(v[1])}]
        return change(*v)
    return {f: go(facts[f]) for f in sorted(facts)}


def lean_fact_values(facts, *tags):
    out = []
    lean_fact_map(facts, lambda tag, v: out.append(v) if tag in tags else None)
    return out


def lean_fact_fields(facts, ex, name):
    """A member's facts as the fields of an export."""
    def go(v):
        if not isinstance(v, list):
            return v if isinstance(v, str) else bool(v)
        if v[0] == "list":
            return [go(x) for x in v[1]]
        if v[0] == "map":
            return {f: go(x) for f, x in v[1].items()}
        return {"nat": lambda: v[1], "name": lambda: name(v[1]), "expr": lambda: ex[v[1]],
                "level": lambda: ex["level", v[1]]}[v[0]]()
    return {f: go(v) for f, v in facts.items()}


def lean_parse_export'''

edits = [
    ("\ndef lean_parse_export", ADDED),
    ('LEAN_FORMAT = "3.1.0"', 'LEAN_FORMAT = "3.2.0"'),
    ('"version": "3.1.0"}, "format": {"version": "3.1.0"}', '"version": "3.2.0"}, "format": {"version": "3.2.0"}'),
    # Reading: a theorem's unknown fields, a rule's and an expression's are still refused.
    ("    lean_only(v, LEAN_DECLARATIONS[kind])\n", '    if kind in ("thm", "inductive"):\n        lean_only(v, LEAN_DECLARATIONS[kind])\n'),
    ("        for part, fields in LEAN_BLOCK.items():\n            for member in v[part]:\n                lean_only(member, fields)\n", ""),
    # Translating: the facts come last, a member at a time.
    ('"rec": int(ty["isRec"]), "reflexive": int(ty["isReflexive"]),', ""),
    ('                d = lean_definition_object(t.form("lean4/" + kind,',
     '                rest["facts"] = lean_facts(t, [(kind, v["levelParams"], v)])\n'
     '                d = lean_definition_object(t.form("lean4/" + kind,'),
    ('t.form("lean4/quot", 0, consts=consts)',
     't.form("lean4/quot", 0, consts=consts, facts=lean_facts(t, [("quot", q["levelParams"], q) for q in qs]))'),
    ('                d = lean_definition_object(t.form("lean4/inductive",',
     '                facts = lean_facts(t, [("types", x["levelParams"], x) for x in types]\n'
     '                                   + [("ctors", ctor_of[c]["levelParams"], ctor_of[c]) for x in types for c in x["ctors"]]\n'
     '                                   + [("recs", r["levelParams"], r) for r in recs])\n'
     '                d = lean_definition_object(t.form("lean4/inductive",'),
    ("types=out_types, recs=out_recs)", "types=out_types, recs=out_recs, facts=facts)"),
    # The form: `facts` has a map for each member. Its expressions are the last roots, so that the
    # rules on tables, universe parameters and references cover them.
    ("def lean_parts(k):", '''def lean_parts(k):
    return lean_shape_parts(k) + [
        (n, lean_fact_values(f, "level", "expr"))
        for n, f in zip(lean_members(k) or [k["uparams"]], k.get("facts", []), strict=k["type"] != "lean4/expr")]


def lean_shape_parts(k):'''),
    ('    out = [rule["ctor"] for r in k.get("recs", []) for rule in r["rules"]]\n',
     '    out = [rule["ctor"] for r in k.get("recs", []) for rule in r["rules"]]\n'
     '    out += [r for f in k.get("facts", []) for r in lean_fact_values(f, "name")]\n'),
    ('"rules", "ctor", "hints"):', '"rules", "ctor", "hints", "facts"):'),
    ('("name", "ty", "indices", "rec", "reflexive", "nested", "ctors")', '("name", "ty", "indices", "nested", "ctors")'),
    ('if t["rec"] not in (0, 1) or t["reflexive"] not in (0, 1) or', "if"),
    # The recursors that the kernel derives: the table changes, so the facts' positions do.
    ('    out["types"] = types\n', '    out["types"] = types\n'
     '    out["facts"] = [lean_fact_map(f, lambda tag, v: [tag, next(at) if tag in ("level", "expr") else v]) for f in k["facts"]]\n'),
    # Writing: each member's facts, as fields.
    ("    decl_lines = []\n", '''    decl_lines = []

    def stated(k, i, ups, own):
        f = k["facts"][i]
        ex = part(k, lean_fact_values(f, "level", "expr"), ups, own)
        for j in lean_fact_values(f, "level"):
            ex["level", j] = next(l for l, e in [(b["sort"], b["ie"]) for b in lines if "sort" in b] if e == ex[j])
        return lean_fact_fields(f, ex, lambda r: name(ref_name(r, own)))

'''),
    ('"type": ex[k["ty"]], "value": ex[k["value"]]}}\n        elif',
     '"type": ex[k["ty"]], "value": ex[k["value"]]}}\n            next(iter(line.values())).update(stated(k, 0, ups, h))\n        elif'),
    ('"name": c, "type": ex[q["ty"]]}}', '"name": c, "type": ex[q["ty"]], **stated(k, quot, ups, h)}}'),
    ('"type": ex[x["ty"]]})', '"type": ex[x["ty"]], **stated(k, len(types) + len(out_ctors), ups, h)})'),
    ('"isRec": bool(t["rec"]),', ""),
    ('"isReflexive": bool(t["reflexive"]), ', "**stated(k, ti, ups, h), "),
    ('"rules": rules, "type": rex[r["ty"]]})', '"rules": rules, "type": rex[r["ty"]], **stated(k, at + ri, rups, h)})'),
    # The form's bytes.
    ('(SPEC / f"languages/{name}.cddl").read_text()}',
     '(CDDL if name == "lean4" else (SPEC / f"languages/{name}.cddl").read_text())}'),
]


def changed(source, edits):
    for old, new in edits:
        assert source.count(old) == 1, (source.count(old), old)
        source = source.replace(old, new)
    return source


CDDL = (root / "spec/languages/lean4.cddl").read_text()
CDDL = changed(CDDL, [('"rec": uint, "reflexive": uint, ', ""), ("lean4-builtins = {", '''fact = 0 / 1 / tstr / ["nat", uint] / ["name", reference] / ["level", uint] / ["expr", uint]
  / ["list", [* fact]] / ["map", { * tstr => fact }]

lean4-builtins = {''')])
for form in ("def", "opaque", "axiom", "inductive", "quot"):
    at = CDDL.index("\n}\n", CDDL.index(f"lean4-{form} = {{"))
    CDDL = CDDL[:at] + '\n  "facts": [+ { * tstr => fact }],' + CDDL[at:]

source = changed((root / "vectors/check.py").read_text(), edits)
source, n = re.subn(r'(    "lean4/(?:def|opaque|axiom|inductive|quot)": \(.*?),?\),\n', r'\1, "facts"),\n', source)
assert n == 5, n
check = types.ModuleType("check")
check.__file__, check.CDDL, check.KINDS = str(root / "vectors/check.py"), CDDL, dict(kinds)
exec(compile(source, "check.py", "exec"), check.__dict__)

THEOREMS = ["P.triv", "below_self", "eta", "uses"]


def export(names):
    with tempfile.TemporaryDirectory() as t:
        subprocess.run([lean / "lean", "-o", f"{t}/Facts.olean", here / "Facts.lean"], check=True, env=env)
        return subprocess.run([lean / "leanexport", "Facts", "--", *names], check=True, capture_output=True,
                              text=True, env=env | {"LEAN_PATH": t}).stdout


def records(line):
    """(kind of record, record) of each member that a declaration's line has."""
    for kind, v in line.items():
        if kind == "inductive":
            yield from ((part, m) for part in ("types", "ctors", "recs") for m in v[part])
        elif kind in ("axiom", "def", "opaque", "quot"):
            yield kind, v


def edited(text, name, facts):
    """The export with `facts`, or what it gives for (export, record), added to the declaration `name`."""
    ex, out = check.lean_parse_export(text), []
    for line in text.splitlines():
        d = json.loads(line)
        for _, m in records(d):
            if ".".join(map(str, ex[0][m["name"]])) == name:
                m |= facts(ex, m) if callable(facts) else facts
                line = json.dumps(d)
        out.append(line)
    return "\n".join(out)


def translated(text):
    language, objects, refs, _ = check.lean_translate_language(check.lean_parse_export(text))
    return language, objects, {".".join(map(str, n)): r for n, r in refs.items()}


def composed(t, name):
    """The export that composition writes for a theorem, from its objects alone."""
    language, objects, refs = t
    _, c, g = refs[name]
    return check.lean_export(objects[c.hash], objects[g.hash], objects, {}, "4.38.0-rc2",
                             "f0762daa887268d43a6198ba4c4eed7f8e3ad59b", check.Link(language))[0]


def verdict(text):
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson") as f:
        f.write(text)
        f.flush()
        run = subprocess.run([lean / "leanchecker", "--from-export", f.name], capture_output=True, text=True)
    if run.returncode == 0:
        return "accepts"
    message = re.sub(r"(bafyrei\w+\.)+", "", " ".join((run.stderr or run.stdout).split()))
    message = re.sub(r"bafyrei\w+", "the theorem", message)
    return "refuses: " + message.removeprefix("Lean default kernel rejects the solution: ").removeprefix(
        "while replaying declaration ")[:120]


def short(r):
    return check.text_form(r[1].hash)[-6:]


def facts_of(t, name):
    r = t[2][name]
    return t[1][r[1].hash]["body"]["facts"][r[2] if r[0] == "member" else 0]


builtins = [n for n, _ in check.LEAN_BUILTINS]
text = export(builtins + THEOREMS)
other = export(THEOREMS[::-1] + builtins[::-1])  # the same declarations, numbered otherwise
real = translated(text)
assert translated(other)[2] == real[2] and text != other

print("1. Lean 4.38's own facts")
for n in ("P", "P.below", "Prod", "Nat"):
    print(f"  {n:8} {short(real[2][n])} {facts_of(real, n)}")
for n in THEOREMS:
    print(f"  {n:10} from objects: Lean 4.38 {verdict(composed(real, n))}")

print("2. One fact flipped, and what Lean 4.38 says of a theorem that uses the type")
for n, theorem in (("P", "P.triv"), ("P.below", "below_self"), ("Prod", "eta")):
    for fact, value in facts_of(real, n).items():
        flipped = translated(edited(text, n, {fact: not value}))
        assert short(flipped[2][n]) != short(real[2][n])
        print(f"  {n:8} {fact:16} {bool(value)} -> {not value}: {verdict(composed(flipped, theorem))}")

print("3. Made-up facts of every kind, on every kind of declaration")


def everything(ex, m):
    names, levels, exprs, _ = ex
    at = {n: i for i, n in names.items()}
    one = next(i for i, l in levels.items() if l[0] == "succ" and levels[l[1]][0] == "zero")
    return {"madeFlag": True, "madeText": "text", "madeCount": 5, "madeName": at["Nat",], "madeLevel": one,
            "madeExpr": m["type"], "madeNames": [at["Nat",], at["Nat", "zero"]],
            "madeGroup": {"count": 7, "expr": m["type"]}}


MADE = {"madeCount": "Nat", "madeName": "Name", "madeLevel": "Level", "madeExpr": "Expr", "madeNames": "Name",
        "madeGroup.count": "Nat", "madeGroup.expr": "Expr"}
check.KINDS |= {f"{r}.{f}": k for r in ("axiom", "def", "opaque", "quot", "types", "ctors", "recs") for f, k in MADE.items()}
for record, n, theorem in (("types", "P", "P.triv"), ("ctors", "P.s", "P.triv"), ("recs", "P.rec", "P.triv"),
                           ("types", "Prod", "eta"), ("recs", "Prod.rec", "eta"), ("def", "two", "uses"),
                           ("opaque", "hidden", "uses"), ("axiom", "given", "uses"), ("quot", "Quot.mk", "uses")):
    a, b = (translated(edited(x, n, everything)) for x in (text, other))
    out = composed(a, theorem)
    # What was written, read back: the value of each field, whatever its number.
    ex = check.lean_parse_export(out)
    [m] = [m for line in out.splitlines() for r, m in records(json.loads(line)) if "madeFlag" in m]
    assert (m["madeFlag"], m["madeText"], m["madeCount"], m["madeGroup"]["count"]) == (True, "text", 5, 7)
    assert [ex[0][i][-1] for i in [m["madeName"], *m["madeNames"]]] == ["Nat", "Nat", "zero"]
    assert ex[1][m["madeLevel"]] == ("succ", 0) and m["madeExpr"] == m["madeGroup"]["expr"] == m["type"]
    same = "one ID in both files" if a[2][n] == b[2][n] else "TWO IDS"
    print(f"  {record:6} {n:9} {short(real[2][n])} -> {short(a[2][n])}, {same}, all written back")

print("4. Real fields of Lean's, read as if they were new: their kinds come from Kinds.lean alone")
shape = dict(check.LEAN_BLOCK)
check.LEAN_BLOCK["ctors"] = shape["ctors"].replace("cidx induct ", "")
check.LEAN_BLOCK["recs"] = shape["recs"].replace("all ", "").replace("numMotives", "")
a, b = translated(text), translated(other)
print("  P.s  ", facts_of(a, "P.s"), "\n  P.rec", facts_of(a, "P.rec"))
print("  one ID in both files:", a[2] == b[2], "| Lean 4.38", verdict(composed(a, "P.triv")))
check.LEAN_BLOCK.update(shape)

print("5. A number that is taken for a count, and isn't one")
wrong = lambda ex, m: {"madeWrong": m["type"]}
for kind in ("Expr", "Nat"):
    check.KINDS["types.madeWrong"] = kind
    ids = [short(translated(edited(x, "P", wrong))[2]["P"]) for x in (text, other)]
    print(f"  read as {kind}: {ids[0]} and {ids[1]} in two files of the same declarations")
del check.KINDS["types.madeWrong"]


def refused(text):
    try:
        translated(text)
        return "TRANSLATED"
    except check.Invalid as e:
        return f"refused: {e}"


print("6. What is refused")
print("  a number of a kind nobody stated:", refused(edited(text, "P", {"madeWrong": 5})))
thm = lambda s: s.replace('{"thm":{', '{"thm":{"madeFlag":true,')
print("  a theorem's new field:", refused(thm(text)))
print("  an expression's new field:", refused(text.replace('{"app":{', '{"app":{"madeFlag":true,', 1)))

print("7. A fact on a built-in makes a language")
print("  Nat with madeFlag:", check.text_form(real[0])[-6:], "->",
      check.text_form(translated(edited(text, "Nat", {"madeFlag": True}))[0])[-6:])
