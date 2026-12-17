"""Compares two releases' fingerprint tables (Fingerprint.lean on each).
usage: report.py <old.tsv> <new.tsv> <package>   (Init, Std, Lean, Batteries or Mathlib)

For the package's theorems: how many statements reach none of the changed built-ins (they mean the
same in the new language), how many land on a statement the new release has (same fingerprint),
and the first changes behind the rest: constants whose content the new release lacks while it has every
one of their dependencies. Fingerprints are by content, so a renamed constant is not a change."""
import collections, sys, threading

def load(path):
    rows = {}
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        rows[f[0]] = dict(module=f[1], thm=f[2] == "true", mask=int(f[3]), fp=f[5], deps=[d for d in f[6].split(",") if d])
    return rows

def main():
    old, new, package = load(sys.argv[1]), load(sys.argv[2]), sys.argv[3]
    kept = {r["fp"] for r in new.values()}
    same = lambda n: old[n]["fp"] in kept
    thms = [n for n, r in old.items() if r["thm"] and r["module"].split(".")[0] == package]
    firsts = {n for n in old if not same(n) and all(d not in old or d == n or same(d) for d in old[n]["deps"])}
    memo = {}
    def behind(n, stack):
        if n in memo: return memo[n]
        if n not in old or n in stack or same(n): return frozenset()
        stack.add(n)
        r = {n} if n in firsts else set()
        for d in old[n]["deps"]: r |= behind(d, stack)
        stack.discard(n)
        memo[n] = frozenset(r); return memo[n]
    avoid = sum(1 for n in thms if old[n]["mask"] == 0)
    land = sum(1 for n in thms if same(n))
    moved = [n for n in thms if not same(n)]
    print(f"{package}: {len(thms)} theorems; statement reaches no changed built-in: {avoid} ({100*avoid/len(thms):.1f}%);"
          f" lands on a new statement: {land} ({100*land/len(thms):.1f}%); moved: {len(moved)}")
    need = [behind(n, set()) for n in moved]
    count = collections.Counter(r for s in need for r in s)
    print(f"  first changes behind the moved: {len(count)}")
    for r, c in count.most_common(8): print(f"  {c:7d}  {r}")
    chosen, covered = set(), []
    for k in range(1, 101):
        left = collections.Counter(r for s in need if not s <= chosen for r in s if r not in chosen)
        if not left: break
        chosen.add(left.most_common(1)[0][0])
        if k in (1, 5, 10, 50, 100): covered.append(f"{k}: {100*sum(1 for s in need if s <= chosen)/len(need):.0f}%")
    print("  moved statements whose first changes are all among the k most common:", ", ".join(covered))

sys.setrecursionlimit(1 << 20); threading.stack_size(1 << 29)
t = threading.Thread(target=main); t.start(); t.join()
