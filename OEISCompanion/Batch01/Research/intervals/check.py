"""A110835 finite test using only the narrow rows. Python 3.11+."""
from math import isqrt
from sys import argv

def sieve(limit):
    flags = bytearray(b'\x01') * (limit+1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = b'\x00'*((limit-p*p)//p+1)
    return flags

def run(N, J):
    assert 2 <= J <= N
    flags = sieve(N*N)
    count = contained = 0
    for n in range(2, N+1):
        b = max(1, n-6*isqrt(2*n))
        if n <= J:
            for m in range(1, b):
                k = isqrt(n*m)+1
                t = isqrt(k*k-n*m)
                i, j = k+t, k-t
                assert 0 < j < i < n and i-j <= 2*isqrt(2*i)
                assert n*m <= i*j and i*(j+1) <= n*(m+1)
                contained += 1
        for m in range(b,n):
            if flags.find(b'\x01', n*m, n*(m+1)+1) == -1:
                raise RuntimeError(f'prime-free interval at {(n,m)}')
            count += 1
    print(f'N={N}, strict triangular row count={N*(N-1)//2}')
    print(f'Rows checked directly with Eratosthenes and inclusive endpoints={count}')
    print(f'Rows covered by containment={N*(N-1)//2-count}')
    print(f'Distant-row geometric checks through width {J}={contained}')

if __name__ == '__main__':
    run(*(map(int,argv[1:]) if len(argv)>1 else (10000,1000)))
