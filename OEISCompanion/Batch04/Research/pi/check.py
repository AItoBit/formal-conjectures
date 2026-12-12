"""A011545. Exact finite verification via rational enclosures, Python 3.9+."""
import hashlib
import math
import sys


def atan_bounds(q, scale):
    """Return strict integer lower/upper bounds on scale * atan(1/q), q>=2."""
    u = scale // q
    i = s = 0
    while True:
        term = u // (2*i + 1)
        if term == 0:
            # Rounding of i terms costs < i units and the remaining
            # alternating tail is no larger than the first omitted term.
            return s-i-1, s+i+1
        s += (-term if i % 2 else term)
        i += 1
        u //= q*q


def digits_pi(places):
    # Machin's identity, keeping 30 extra places for rounding.
    guard = 10**30
    scale = guard * 10**places
    a, b = atan_bounds(5, scale)
    c, d = atan_bounds(239, scale)
    lo = (16*a - 4*d) // guard
    hi = (16*b - 4*c) // guard
    if lo != hi:
        raise ArithmeticError("increase guard precision")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    digits = str(lo)
    if len(digits) != places + 1 or not digits.startswith("314159265358979323846"):
        raise ArithmeticError("unexpected prefix")
    return digits


def verify(limit=50_000):
    digits = digits_pi(limit+20)
    moduli = (16, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
              59, 61, 67, 71, 73, 79, 83, 89, 97)
    modulus = math.prod(moduli)
    squares = [{(j*j) % p for j in range(p)} for p in moduli]
    residue = extra = 0
    for n, digit in enumerate(digits[:limit+1]):
        residue = (residue * 10 + int(digit)) % modulus
        if all(residue % p in table for p, table in zip(moduli, squares)):
            extra += 1
            v = int(digits[:n+1])
            if math.isqrt(v)**2 == v:
                raise ArithmeticError(f"square at {n}")

    # At n=0 the open interval is (pi,4). For n=1 check that the
    # fractional part starts with a digit <=7, leaving a gap > 2/10.
    if int(digits[2]) > 7:
        raise ArithmeticError("insufficient gap at n=1")
    # For n>=2 let r be the number of initial nines after the prefix.
    # If the next digit is <=8, gap > 10^(-r-1). Here r+2 <= n suffices.
    run = longest = 0
    for n in range(len(digits)-1, 1, -1):
        if n <= limit:
            if n+run+1 >= len(digits) or run+2 > n:
                raise ArithmeticError(f"gap test inconclusive at {n}")
            longest = max(longest, run)
        run = run+1 if digits[n] == "9" else 0
    print(f"A011545 n=0..{limit}: {limit+1} nonsquares, {limit+1} empty intervals")
    print(f"Exact square roots after modular sieve: {extra}. Longest run of 9s: {longest}.")
    print("SHA256 of digits (including 3, no dot, through n=limit):",
          hashlib.sha256(digits[:limit+1].encode("ascii")).hexdigest())


if __name__ == "__main__":
    verify()
