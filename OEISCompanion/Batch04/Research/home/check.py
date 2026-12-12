"""Exact finite checks for OEIS A037274. Run with Python 3, without -O."""
from functools import lru_cache
from fractions import Fraction
from math import isqrt

LIMIT = 1_000_000
START_MAX = 10_000
CAP = 100_000_000
MAX_FACTOR = 2_000_000_000
assert __debug__ and CAP <= MAX_FACTOR and isqrt(MAX_FACTOR) <= LIMIT
spf = list(range(LIMIT + 1))
for i in range(2, isqrt(LIMIT) + 1):
    if spf[i] == i:
        for j in range(i * i, LIMIT + 1, i):
            if spf[j] == j:
                spf[j] = i
trial = [p for p in range(2, isqrt(MAX_FACTOR) + 1) if spf[p] == p]


def factors(n):
    """Ascending prime factors with repetitions, valid for 2 <= n <= MAX_FACTOR."""
    assert 2 <= n <= MAX_FACTOR
    if n <= LIMIT:
        while n > 1:
            yield spf[n]
            n //= spf[n]
    else:
        for p in trial:
            if p * p > n:
                break
            while n % p == 0:
                yield p
                n //= p
        if n > 1:
            yield n


def splice(n):
    return int("".join(map(str, factors(n))))


def single_steps():
    count = triples = 0
    best, witness = 0, 0
    for n in range(2, LIMIT + 1):
        s = splice(n)
        if spf[n] == n:
            assert s == n
            continue
        count += 1
        gap2 = (s - n) ** 2
        assert s > n and gap2 >= 12 * n + 1
        assert (gap2 == 12 * n + 1) == (n == 14)
        cofactor = n // spf[n]
        if spf[cofactor] != cofactor:
            triples += 1
            assert (s - n) ** 3 >= n ** 2
        if witness == 0 or gap2 * witness < best * n:
            best, witness = gap2, n
    assert splice(21) == 37 and (37 - 21) ** 2 < 13 * 21
    print(f"2..{LIMIT}: {count} composite steps and {LIMIT - 1 - count} fixed primes")
    print(f"three or more factors: {triples} passed the cubic bound")
    print(f"minimum squared gap / n = {Fraction(best, witness)} at n={witness}, "
          f"S(n)={splice(witness)}")


@lru_cache(maxsize=None)
def step(n):
    return splice(n)


def orbit(n):
    x, k = n, 0
    while x <= CAP:
        assert n + 2 * k * (k + 2) <= x
        y = step(x)
        if y == x:
            assert list(factors(x)) == [x]
            return k, x
        assert y > x and (y - x) ** 2 >= 12 * x
        x, k = y, k + 1
    return k, None


def trajectories():
    assert orbit(25) == (3, 773)
    assert orbit(35) == (3, 1129)
    assert [step(n) for n in [49, 77, 711, 3379]] == [77, 711, 3379, 31109]
    stopped, reached = [], []
    for n in range(2, START_MAX + 1):
        k, p = orbit(n)
        if p is None:
            stopped.append(n)
        else:
            reached.append((k, n, p))
    print(f"2..{START_MAX}: {len(reached)} reached a prime, "
          f"{len(stopped)} stopped above {CAP}")
    print(f"longest completed (steps, seed, prime) = {max(reached)}")
    print(f"first ten seeds stopped at cutoff = {stopped[:10]}")


def consecutive_small():
    """Check the inverse construction of the paper proof on a nonempty case."""
    N, L = 10**9, 10**6
    x = 1_110_910_693
    y = splice(x)
    z = splice(y)
    assert N <= x < y < z < 2*N and y - x < L and z - y < L
    a, b = factors(x)
    c, d = factors(y)
    B, C = 10**len(str(b)), 10**len(str(d))
    s = B - b
    assert B <= C and 0 < s*N < L*B
    t, remainder = divmod(c * (C - d), B)
    assert remainder == s and 0 < t*B < L
    w = t*B + s
    large, = (p for p in factors(w) if p*p > L)
    reconstructed_y = large * (C - w//large)
    reconstructed_x = ((reconstructed_y + s)//B - 1) * (B - s)
    assert (reconstructed_x, reconstructed_y) == (x, y)
    print(f"two small steps: {x} -> {y} -> {z}, recovered using {(B, C, s, t)}")


if __name__ == "__main__":
    single_steps()
    trajectories()
    consecutive_small()
