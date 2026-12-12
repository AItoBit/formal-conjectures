"""Finite checks for A017666, independent of the Lean development. Python ≥3.9."""
from array import array
from math import gcd, isqrt

LIMIT = 1_000_000
DIRECT = 2_000


def tables(limit):
    """Build the smallest prime factor table, then sigma, tau and squarefreeness."""
    spf = array('I', range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:
            for j in range(p*p, limit+1, p):
                if spf[j] == j:
                    spf[j] = p
    sigma = array('I', [0, 1]) + array('I', [0])* (limit-1)
    tau = array('I', [0, 1]) + array('I', [0])* (limit-1)
    squarefree = bytearray(limit+1)
    squarefree[1] = True
    for n in range(2, limit + 1):
        p = spf[n]
        m, pp, s, t = n, 1, 1, 1
        while m % p == 0:
            m //= p
            pp *= p
            t += 1
            s += pp
        sigma[n] = s * sigma[m]
        tau[n] = t * tau[m]
        squarefree[n] = (t == 2 and squarefree[m])
    return spf, sigma, tau, squarefree


def practical(n, spf, sigma):
    """Stewart–Sierpiński criterion on increasingly ordered prime powers."""
    covered = 1
    while n > 1:
        p = spf[n]
        if p > covered + 1:
            return False
        q = 1
        while n % p == 0:
            q *= p
            n //= p
        covered *= sigma[q]
    return True


def check(limit=LIMIT):
    spf, sigma, tau, squarefree = tables(limit)
    ok = bytearray(practical(n, spf, sigma) for n in range(limit+1))
    ok[0] = False
    for n in range(1, min(DIRECT, limit)+1):
        bits = 1
        ds = [d for d in range(1, n+1) if n % d == 0]
        for d in ds:
            bits |= bits << d
        assert sum(ds) == sigma[n] and len(ds) == tau[n]
        assert (bits & ((1 << (n+1))-1) == (1 << (n+1))-1) == bool(ok[n])
        if ok[n]:
            assert bits == (1 << (sigma[n]+1))-1
    counts = [0]*5
    first_uncovered = []
    for n in range(1, limit+1):
        g = gcd(n, sigma[n])
        d = n//g
        if not ok[d]:
            continue
        assert ok[n], (n, d, g)
        bound = sigma[d] + 2
        two_part = g & -g
        flags = [squarefree[g], g < bound**3, g//two_part < (sigma[d*two_part]+2)**3]
        for k, value in enumerate([1, *flags, any(flags)]):
            counts[k] += value
        if not any(flags) and len(first_uncovered) < 10:
            first_uncovered.append(n)
    print('Range 1 to', limit)
    print('Independent exact subset-sum check through', min(DIRECT, limit))
    print('Practical n', sum(ok))
    print('Practical a(n)', counts[0])
    print('Failures of the implication', 0)
    print('Among inputs with practical denominator (counts overlap)')
    print('  squarefree gcd', counts[1])
    print('  cubic bound', counts[2])
    print('  cubic bound after extracting the power of two', counts[3])
    print('  union of the three conditions', counts[4])
    print('First inputs outside all three sufficient conditions', first_uncovered)


if __name__ == '__main__':
    check()
