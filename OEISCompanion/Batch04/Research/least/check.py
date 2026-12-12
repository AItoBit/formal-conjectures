"""Exact, finite cross-checks for A034693 and A034694. Python 3, standard library."""
from fractions import Fraction
from math import isqrt


def primes_upto(bound):
    bits = bytearray(b'\x01') * (bound + 1)
    bits[:2] = b'\x00\x00'
    for p in range(2, isqrt(bound) + 1):
        if bits[p]:
            bits[p*p::p] = bytes(1 + (bound - p*p) // p)
    return bits


def main():
    N = 2_000_000
    table = primes_upto(60_000_000)
    trial = [p for p in range(2, 100_001) if table[p]]

    def prime(x):
        if x < len(table):
            return table[x]
        if isqrt(x) > 100_000:
            raise ValueError("trial division limit exceeded")
        for p in trial:
            if p*p > x:
                break
            if x % p == 0:
                return False
        return True

    worst_num, worst_den, tightest = 0, 1, None
    largest_k, largest_p = (0, 0), (0, 0)
    for n in range(1, N + 1):
        # For n odd and n > 1, an odd k makes n*k+1 even and >= 4.
        step = 2 if n > 1 and n % 2 else 1
        k = step
        while not prime(n*k + 1):
            k += step
        p = n*k + 1
        num, den = (k-1)**4, n**3
        if num >= den or (n > 1 and (k >= n or p >= n*n)):
            raise ArithmeticError((n, k, p))
        if n == 19:
            if k != 10 or (k - 1)**100 < n**74:
                raise ArithmeticError("0.74 counterexample check failed")
            print("At n=19, k=10, p=191. The exponent 0.74 fails.")
        if num*worst_den > worst_num*den:
            worst_num, worst_den, tightest = num, den, n
        if k > largest_k[0]:
            largest_k = (k, n)
        if p > largest_p[0]:
            largest_p = (p, n)
    print(f"Checked 1 <= n <= {N}, weak bounds only at n >= 2. No failures.")
    print(f"Max (k-1)^4/n^3 = {Fraction(worst_num, worst_den)} at n={tightest}")
    print(f"Max k = {largest_k[0]} first at n={largest_k[1]}")
    print(f"Max p = {largest_p[0]} first at n={largest_p[1]}")


if __name__ == '__main__':
    main()
