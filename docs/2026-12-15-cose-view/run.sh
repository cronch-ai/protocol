#!/bin/sh
# Builds the example and verifies its COSE views with go-cose. Needs cargo, go, python3 + cbor2.
set -e
cd "$(dirname "$0")"
out=$(mktemp -d)
(cd signer && cargo build -q --release)
(cd verify && go build -o "$out/verify" .)
python3 view.py signer/target/release/signer "$out"
for f in view tampered stripped today; do
  printf '%-9s ' "$f:"; "$out/verify" "$out/$f.cbor" || true
done
