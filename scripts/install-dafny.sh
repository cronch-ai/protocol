#!/usr/bin/env bash
# Installs the Dafny release pinned in tools/dafny/version into $1 (default: .dafny). Prints the
# directory to add to PATH. Linux x86-64 only.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
version="$(tr -d '[:space:]' < "$root/tools/dafny/version")"
dest="${1:-$root/.dafny}"
dir="$dest/dafny"

if [ ! -x "$dir/dafny" ] || [ "$(cat "$dest/version" 2>/dev/null)" != "$version" ]; then
  rm -rf "$dest" && mkdir -p "$dest"
  url="https://github.com/dafny-lang/dafny/releases/download/v$version/dafny-$version-x64-ubuntu-22.04.zip"
  curl -sSfL "$url" -o "$dest/dafny.zip"
  unzip -q "$dest/dafny.zip" -d "$dest"
  rm "$dest/dafny.zip"
  echo "$version" > "$dest/version"
fi
echo "$dir"
