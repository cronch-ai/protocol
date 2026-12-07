#!/usr/bin/env bash
# Installs a release of Lean (such as 4.37.0-rc1) into $2 (default: .lean) and prints its toolchain
# directory, for tools/lean4/check_release.py. Linux x86-64 only.
set -euo pipefail

release="$1"
root="$(cd "$(dirname "$0")/.." && pwd)"
dest="${2:-$root/.lean}"
dir="$dest/lean-$release-linux"

if [ ! -x "$dir/bin/lean" ]; then
  mkdir -p "$dest"
  curl -sSfL "https://github.com/leanprover/lean4/releases/download/v$release/lean-$release-linux.zip" -o "$dest/lean.zip"
  unzip -q -o "$dest/lean.zip" -d "$dest"
  rm "$dest/lean.zip"
fi
echo "$dir"
