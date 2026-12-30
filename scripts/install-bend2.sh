#!/usr/bin/env bash
# Installs the Bend release pinned in tools/bend2/version into $1 (default: .bend2), checking the
# archive's SHA-256 against tools/bend2/sha256. Prints the directory to add to PATH. Linux x86-64
# only. `--verdict` also needs Lean 4.34.0 on the PATH.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
version="$(tr -d '[:space:]' < "$root/tools/bend2/version")"
sha256="$(tr -d '[:space:]' < "$root/tools/bend2/sha256")"
dest="${1:-$root/.bend2}"

if [ ! -x "$dest/bin/bend" ] || [ "$(cat "$dest/version" 2>/dev/null)" != "$version" ]; then
  rm -rf "$dest" && mkdir -p "$dest"
  name="bend-$version-linux-x64.tar.gz"
  curl -sSfL "https://github.com/bendlang/bend/releases/download/v$version/$name" -o "$dest/$name"
  echo "$sha256  $dest/$name" | sha256sum -c - >/dev/null
  tar --warning=no-unknown-keyword -xzf "$dest/$name" -C "$dest"
  mv "$dest/bend/bin" "$dest/bend/bend2" "$dest/"
  rm -rf "$dest/$name" "$dest/bend"
  echo "$version" > "$dest/version"
fi
echo "$dest/bin"
