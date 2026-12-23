#!/bin/sh
# Prints the goal and construction CIDs that the protocol's translator gives each theorem of
# Merge.lean and Opaque.lean. Needs Lean 4.35.0 (lean, leanexport) and the protocol release's
# cronch-lean4-translate on PATH, and cronch-ai/tactic's scripts/builtins_list.py at $TACTIC.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d)
cp "$here"/*.lean "$t"
cd "$t"
builtins=$(cd "$TACTIC/scripts" && python3 -c "from builtins_list import BUILTINS; print(' '.join(BUILTINS))")
for m in Merge Opaque; do
  lean -o $m.olean $m.lean >/dev/null
  names=$(sed -n 's/^theorem \([^ ]*\).*/\1/p' $m.lean)
  LEAN_PATH=".:$(lean --print-libdir)" leanexport $m -- $builtins $names > $m.ndjson
  cronch-lean4-translate $m.ndjson out-$m > $m.json
  for n in $names; do
    python3 -c "import json,sys; r=json.load(open('$m.json'))['refs']['$n']; print('$n', 'goal', r[2][-6:], 'construction', r[1][-6:])"
  done
done
