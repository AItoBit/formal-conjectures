"""Check A024356 through order 100000 by integer arithmetic (NumPy and SymPy)."""

from hashlib import sha256
from math import isqrt
from struct import pack

import numpy as np
from sympy import Matrix


Q = 10_000_019
N = 100_000


def first_primes(count):
    stop = 16 * count
    while True:
        sieve = np.ones(stop, dtype=bool)
        sieve[:2] = False
        for i in range(2, isqrt(stop - 1) + 1):
            if sieve[i]:
                sieve[i*i::i] = False
        primes = np.flatnonzero(sieve)
        if len(primes) >= count:
            return primes[:count].astype(np.int64)
        stop *= 2


def main():
    if not __debug__:
        raise RuntimeError("Run without -O, assertions are checks.")
    assert N >= 22 and 1 < Q < 2**32
    assert all(Q % i for i in range(2, isqrt(Q) + 1))
    primes = first_primes(2*N - 1)
    # All NumPy integer intermediates are exact, including unreduced dot products.
    assert N * (Q - 1) * int(primes[-1]) < 2**63
    assert 2 * Q * Q < 2**63

    def hankel(n):
        return Matrix(n, n, lambda i, j: int(primes[int(i+j)]))

    def polynomial(n):
        rhs = Matrix([-int(x) for x in primes[n:2*n]])
        coeff = hankel(n).inv_mod(Q) * rhs
        return np.array([int(c) % Q for c in coeff] + [1], dtype=np.int64)

    exact = [int(hankel(n).det(method="bareiss")) for n in range(23)]
    assert [i for i, x in enumerate(exact) if x == 0] == [4]
    assert hankel(4) * Matrix([6, -3, -2, 1]) == Matrix.zeros(4, 1)
    assert all(x % Q for i, x in enumerate(exact) if i != 4)
    print("D(0..22) =", exact, flush=True)

    digest = sha256()
    for value in exact[:7]:
        digest.update(pack("<I", value % Q))

    # Start after the singular order 4, solving at orders 5 and 6 directly.
    previous, current = polynomial(5), polynomial(6)
    prev_h = int(primes[5:11] @ previous) % Q
    assert prev_h * exact[5] % Q == exact[6] % Q
    det = exact[6] % Q
    for n in range(6, N):
        h = int(primes[n:2*n+1] @ current) % Q
        assert h, f"inconclusive at order {n+1}, change modulus"
        det = det * h % Q
        if n + 1 < len(exact):
            assert det == exact[n+1] % Q
        digest.update(pack("<I", det))
        if n + 1 == N:
            break

        moment = int(primes[n+1:2*n+2] @ current) % Q
        alpha = (moment * pow(h, -1, Q) + int(current[-2])) % Q
        beta = h * pow(prev_h, -1, Q) % Q
        following = np.zeros(n + 2, dtype=np.int64)
        following[1:] = current
        following[:-1] -= alpha * current
        following[:-2] -= beta * previous
        following %= Q
        previous, current, prev_h = current, following, h

    print(f"q = {Q}, N = {N}, largest prime = {primes[-1]}")
    print(f"zeros modulo q in [0,N] = [4], D(N) modulo q = {det}")
    print("SHA256 of residues D(0)..D(N), uint32 little endian =", digest.hexdigest())


if __name__ == "__main__":
    main()
