#!/usr/bin/env bash
# Prepares a release: scripts/release.sh 0.16.1
#
# Writes the version once (rust/Cargo.toml's workspace version, js/package.json and its lock,
# Cargo.lock), writes the migration step from the last release, migrations/<last>-<version>.json,
# with its kind computed from the vectors (scripts/step.py), and commits `chore: release <version>`
# on a branch.
# Merging that commit to main publishes the release (release.yml). CI runs scripts/check_release.py,
# which fails a release made any other way, or whose step the vectors on main have since outdated.
#
# Refuses a reencode step that changes objects with no kept source unless the step's hand-written
# vectors are in migrations/<last>-<version>/; js/test/migrate.test.js runs them through migrate().
set -euo pipefail
cd "$(dirname "$0")/.."

version=${1:?usage: scripts/release.sh <version>}
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "not a version: $version" >&2; exit 2; }
[[ -z $(git status --porcelain) ]] || { echo "commit or stash your changes first" >&2; exit 1; }
git rev-parse -q --verify "refs/tags/v$version" >/dev/null && { echo "v$version is released already" >&2; exit 1; }
last=$(git describe --tags --abbrev=0 --match 'v[0-9]*')
step="migrations/${last#v}-$version"

python3 scripts/step.py "$last" HEAD > "$step.json"
kind=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["kind"])' "$step.json")
needs=$(python3 -c 'import json,sys; print(" ".join(json.load(open(sys.argv[1])).get("hand_written", [])))' "$step.json")
if [[ -n $needs ]] && ! compgen -G "$step/*.json" >/dev/null; then
  rm "$step.json"
  echo "${last#v} > $version is a reencode of objects with no kept source: $needs" >&2
  echo "Write their old -> new vectors in $step/, and the conversion in migrate() (cronch-protocol-wasm), first." >&2
  exit 1
fi

sed -i "0,/^version = \".*\"/s//version = \"$version\"/" rust/Cargo.toml
(cd js && npm version "$version" --no-git-tag-version --allow-same-version >/dev/null)
(cd rust && cargo update -w -q)

git switch -q -c "release-$version"
git add rust/Cargo.toml rust/Cargo.lock js/package.json js/package-lock.json "$step.json"
[[ -d $step ]] && git add "$step"
git commit -q -m "chore: release $version"
python3 scripts/check_release.py
echo "${last#v} > $version: $kind step, committed on release-$version"
