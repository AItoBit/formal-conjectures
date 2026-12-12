#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake exe cache get
for module in OEIS LongGapsBetweenPrimes Greathouse; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
    lean -j1 -DElab.async=false -DwarningAsError=true -o "$1/$2.olean" "$2.lean"' _ "$out" "$module" | tee "$out/$module.log"
done
python3 Verification/check.py "$out/OEIS.log" "$out/LongGapsBetweenPrimes.log" "$out/Greathouse.log"
