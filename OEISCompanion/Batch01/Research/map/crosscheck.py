"""Cross-check the compressed search on small boxes using an uncompressed sieve."""
from math import isqrt
import re
import subprocess
import sys


def brute(bits):
    ceiling = 1 << bits
    values = [0] * ceiling
    bit = 1
    for p in range(2, ceiling):
        if values[p] == 0:
            for k in range(p, ceiling, p):
                values[k] = min(ceiling, values[k] + bit)
            bit = min(ceiling, 2 * bit)
    candidates = set(values) - {0, ceiling}
    hits = exits = longest = 0
    for x in candidates:
        path = set()
        while 0 < x < ceiling:
            assert x not in path
            path.add(x)
            x = values[x]
        hits += int(x == 0)
        exits += int(x == ceiling)
        longest = max(longest, len(path))
    return [len(candidates), hits, exits, longest]


for b in range(2, 19):
    result = subprocess.check_output([sys.argv[1], str(b)], text=True)
    line = result.splitlines()[1]
    assert list(map(int, re.findall(r"=(\d+)", line))) == brute(b), (b, result)
print("Brute-force sieve agrees with all four statistics for bits=2..18.")


def prime_factors(n):
    p = 2
    out = []
    while p <= isqrt(n):
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


v = 38
for _ in range(4):
    factors = prime_factors(v)
    print(v, factors)
    if _ < 3:
        v = sum(1 << (sum(prime_factors(k) == [k] for k in range(2, p + 1)) - 1)
                for p in set(factors))
assert factors == [3, 3, 37, 71, 190483425427]
