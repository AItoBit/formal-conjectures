#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
targets=()
for n in 2 40 41 224 945 1146 1157 1599 2326 2407; do
  targets+=("FormalConjectures.OEIS.«${n}»")
done
lake env lean --version
lake --wfail build "${targets[@]}"

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
for file in verification/Audit OEISProofs HaslerSieve; do
  lake env lean -DwarningAsError=true "$base/$file.lean" | tee "$logs/${file##*/}.log"
done
python3 "$base/verification/check.py" "$logs"
