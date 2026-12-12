"""Exact checks with Python 3, requiring only the standard library."""
from math import isqrt


def small_primes(bound):
    return [p for p in range(3, bound + 1, 2)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def table(limit, bound):
    # x = 2^(2^n), y = 2^n, both reduced modulo p.
    factors = {}
    for p in small_primes(bound):
        x, y = 2, 1
        for n in range(limit + 1):
            if n >= 5 and (x + y - 1) % p == 0:
                factors.setdefault(n, p)
            x = x*x % p
            y = 2*y % p
    return factors


def main():
    limit, bound = 8192, 2000
    assert bound < (2 ** (2 ** 5) + 2 ** 5 - 1)
    factors = table(limit, bound)
    for n, p in factors.items():
        assert (pow(2, pow(2, n, p - 1), p) + pow(2, n, p) - 1) % p == 0
    assert all(factors[n] == 7 for n in range(5, limit + 1, 6))
    print(f"A119563 indices 5..{limit}, trial prime limit {bound}")
    print("Certified composite by a small factor", len(factors))
    print("No factor found in this range", limit - 4 - len(factors))
    print("Least factors found at indices 5..13", [factors[n] for n in range(5, 14)])
    # Keller's factor tests the failed induction step, not the sequence at n=5.
    m = 2**13 - 1
    q = 338193759479
    assert all(m % d for d in range(2, isqrt(m) + 1))
    assert 1 < q < 2**m - 1 and pow(2, m, q) == 1
    print("Mersenne successor of 8191 is composite, factor", q)
    c4 = 2**127 - 1
    # A factor of the companion PLUS number, reported in OEIS A007013.
    v = 886407410000361345663448535540258622490179142922169401
    assert pow(2, c4, v) == v - 1
    assert pow(2, c4, v) != 1
    print("A007013 companion factor tested, remainder for c5 modulo v", v - 2)


if __name__ == "__main__":
    main()
