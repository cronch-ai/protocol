#!/usr/bin/env bash
# Installs the Verus release pinned in rust/verus-version, and the Rust toolchain it needs, into
# $1 (default: .verus). Prints the directory to add to PATH. Linux x86-64 only.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
version="$(tr -d '[:space:]' < "$root/rust/verus-version")"
dest="${1:-$root/.verus}"
dir="$dest/verus-x86-linux"

if [ ! -x "$dir/verus" ] || ! grep -q "\"$version\"" "$dir/version.json"; then
  rm -rf "$dest" && mkdir -p "$dest"
  url="https://github.com/verus-lang/verus/releases/download/release/$version/verus-$version-x86-linux.zip"
  curl -sSfL "$url" -o "$dest/verus.zip"
  unzip -q "$dest/verus.zip" -d "$dest"
  rm "$dest/verus.zip"
fi

# Verus runs on the toolchain it was built with: the first word of version.json's "toolchain".
toolchain="$(sed -n 's/.*"toolchain": "\([^ "]*\).*/\1/p' "$dir/version.json")"
rustup toolchain install "$toolchain" --profile minimal >&2
echo "$dir"
