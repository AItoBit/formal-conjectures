#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for name in pi practical hankel least asymptotic home; do
  printf '\n--- %s ---\n' "$name"
  (cd "Research/$name" && python3 check.py)
done
