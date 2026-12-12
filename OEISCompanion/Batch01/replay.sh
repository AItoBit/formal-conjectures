#!/usr/bin/env bash
# Run from the root of this package with Python 3.11+ and a C++17 compiler.
set -euo pipefail
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
python3 Research/referee/recheck.py OEIS
python3 Research/primes/check_primes.py
python3 Research/exponents/check_factors.py
python3 Research/intervals/check.py
cp Research/digits/certificates.py "$scratch/"
python3 "$scratch/certificates.py" 5
g++ -O3 -std=c++17 -Wall -Wextra Research/map/cycles.cpp -o "$scratch/cycles"
python3 Research/map/crosscheck.py "$scratch/cycles"
"$scratch/cycles" 40
"$scratch/cycles" 47
