#!/usr/bin/env bash
# Installs nanoda (@cronch/lean, from cronch-ai/lean-wasm) into $1 (default: .nanoda) and prints the
# directory to use as NODE_PATH, for tools/lean4/nanoda.mjs.
set -euo pipefail

version="0.5.0"
sha256="ae143a062f38c74830086e90a471a5b1ae33578f081e3f6abd0c039519e71ad6"
root="$(cd "$(dirname "$0")/.." && pwd)"
dest="${1:-$root/.nanoda}"
dir="$dest/node_modules/@cronch/lean"

if [ "$(cat "$dest/version" 2>/dev/null)" != "$version" ]; then
  rm -rf "$dest" && mkdir -p "$dir"
  curl -sSfL "https://github.com/cronch-ai/lean-wasm/releases/download/v$version/cronch-lean-$version.tgz" -o "$dest/lean.tgz"
  echo "$sha256  $dest/lean.tgz" | sha256sum -c --quiet
  tar xzf "$dest/lean.tgz" -C "$dir" --strip-components=1
  rm "$dest/lean.tgz"
  echo "$version" > "$dest/version"
fi
echo "$dest/node_modules"
