"""Carry a lean4export file of release A into release B's language, the way carrying objects would
compose: the changed built-ins become ordinary definitions under fresh names ("old copies"), and a
string literal, which would name A's String.ofList, becomes the application it unfolds to.
usage: carry.py <in.ndjson> <out.ndjson> <name> ..."""
import json, sys
src, dst, changed = sys.argv[1], sys.argv[2], set(sys.argv[3:])
names = {0: ""}
lines = open(src).read().splitlines()
maxe = maxn = 0
for l in lines:
    o = json.loads(l) if l.startswith('{"in"') or '"ie"' in l[:40] else None
    if o is None: continue
    if "in" in o:
        p = o.get("str") or o.get("num"); pre = names[p["pre"]]
        names[o["in"]] = (pre + "." if pre else "") + str(p.get("str", p.get("i"))); maxn = max(maxn, o["in"])
    if "ie" in o: maxe = max(maxe, o["ie"])
idx = {v: k for k, v in names.items()}
need = ["String.ofList", "Char.ofNat", "List.cons", "List.nil", "Char"]
assert all(n in idx for n in need), [n for n in need if n not in idx]
renamed = {idx[n] for n in changed}
out = open(dst, "w"); nexte = maxe + 1; expanded = 0
def new(obj):
    global nexte
    i = nexte; nexte += 1; obj["ie"] = i; out.write(json.dumps(obj, separators=(",", ":")) + "\n"); return i
consts = {}
for l in lines:
    if l.startswith('{"in"'):
        o = json.loads(l)
        if o["in"] in renamed:
            o["str"]["str"] += "_old"
            l = json.dumps(o, separators=(",", ":"))
    elif '"strVal"' in l:
        o = json.loads(l); s = o["strVal"]; expanded += 1
        if not consts:
            for n in need: consts[n] = new({"const": {"name": idx[n], "us": []}})
            consts["List.nil0"] = new({"const": {"name": idx["List.nil"], "us": [0]}})
            consts["List.cons0"] = new({"const": {"name": idx["List.cons"], "us": [0]}})
            consts["nil"] = new({"app": {"fn": consts["List.nil0"], "arg": consts["Char"]}})
            consts["cons"] = new({"app": {"fn": consts["List.cons0"], "arg": consts["Char"]}})
        acc = consts["nil"]
        for ch in reversed(s):
            n = new({"natVal": str(ord(ch))})
            c = new({"app": {"fn": consts["Char.ofNat"], "arg": n}})
            f = new({"app": {"fn": consts["cons"], "arg": c}})
            acc = new({"app": {"fn": f, "arg": acc}})
        l = json.dumps({"app": {"fn": consts["String.ofList"], "arg": acc}, "ie": o["ie"]}, separators=(",", ":"))
    out.write(l + "\n")
print("renamed", len(renamed), "expanded literals", expanded, file=sys.stderr)
