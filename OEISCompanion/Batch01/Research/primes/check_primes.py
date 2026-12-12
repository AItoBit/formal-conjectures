"""Reproduce two independent arithmetic checks. Python 3.10+, no libraries required.

Run from the same directory as Riesel.lean or beside the package's OEIS folder.
A successful Lucas test certifies primality. A skipped candidate is not assumed composite.
"""
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import re


def primes_to(limit):
    primes = []
    for p in range(2, limit + 1):
        if all(p % q for q in primes if q <= isqrt(p)):
            primes.append(p)
    return primes


def check_product(last=100):
    primes = primes_to(5100)
    entries = []
    for n in range(1, last + 1):
        if n == 4:
            continue
        f = factorial(n)
        for k in range(1, 5001):
            f = f * (k+n) // k
            v = f+1
            if any(v % p == 0 and p < v for p in primes if p < 500):
                continue
            if pow(2, f, v) != 1:
                continue
            factors = [p for p in primes if p <= k+n and f % p == 0]
            remainder = f
            for p in factors:
                while remainder % p == 0:
                    remainder //= p
            assert remainder == 1
            for g in range(2, 151):
                if pow(g, f, v) == 1 and all(pow(g, f//p, v) != 1 for p in factors):
                    assert prod(range(k+1, k+n+1)) == f
                    entries.append((n, k, g))
                    break
            else:
                continue
            break
        else:
            raise RuntimeError(f"No certificate found for n={n}")
    assert len(entries) == last-1
    print(f"Lucas certificates for {len(entries)} lengths in [1,{last}] excluding n=4.")
    print("Triples (n,k,g), without any minimality claim")
    print(entries)


def check_cover():
    root = Path(__file__).resolve().parent
    location = next((p for folder in [root, *root.parents] for p in
                    (folder / 'Riesel.lean', folder / 'OEIS' / 'Riesel.lean') if p.is_file()))
    text = location.read_text().split('def witnesses :')[1].split('def candidates')[0]
    pairs = [(int(k), int(m)) for k, m in re.findall(r'\((\d+),(\d+)\)', text)]
    assert len(pairs) == len(set(k for k, _ in pairs)) == 41
    assert all(1 <= k < 509203 and k % 2 == 1 and m >= 1 for k, m in pairs)
    # Independent per-d checks. Lean uses a product tree instead.
    h = prod((k << m) - 1 for k, m in pairs)
    assert all(gcd(h, (1 << d) - 1) == 1 for d in range(1, 16385))
    print("All 41 witnesses avoid the 16384 listed orders.")
    print("Period-24 gcd values", [gcd((509203 << i)-1, 5592405) for i in range(24)])


if __name__ == "__main__":
    check_cover()
    check_product()
