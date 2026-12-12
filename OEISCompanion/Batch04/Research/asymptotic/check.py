"""Pruebas independientes de los pasos finitos de A034693, con la biblioteca estándar.

No se usan para demostrar el resultado asintótico. Se comprueban el desplazamiento
a una unidad, las raíces recíprocas, la cobertura y la propiedad de divisor propio.
"""
from itertools import count
from math import gcd, isqrt, log, prod
from random import Random


def prime(v):
    return v >= 2 and all(v % j for j in range(2, isqrt(v) + 1))


def crt(pairs):
    """Devuelve el representante mínimo no negativo para módulos primos distintos."""
    t, Q = 0, 1
    for residue, p in pairs:
        t += ((residue - t) * pow(Q, -1, p) % p) * Q
        Q *= p
    return t


def experiment(ps, H, c):
    Q = prod(ps)
    B = Q + crt([(-cp, p) for p, cp in zip(ps, c)])
    assert all((B + cp) % p == 0 for p, cp in zip(ps, c))
    r = B
    while gcd(r, Q) > 1:
        r -= 1
    indices = range(1, H + 1)
    old = {j for j in indices if all(j % p != cp for cp, p in zip(c, ps))}
    S = [k for k in indices if gcd(r + k, Q) == 1]
    assert {r + k - B for k in S} <= old
    assert len(S) <= len(old)
    b = pow(r, -1, Q)
    # Una solución por CRT para este ejemplo finito. No proporciona el límite
    # exponencial de la criba simultánea, que en Lean procede del teorema externo.
    aux = (p for p in range(H + 1, Q) if prime(p))
    conditions = []
    for k in S:
        p = next(aux)
        root = {j: (-(b + Q + pow(j, -1, p)) * pow(Q, -1, p)) % p for j in S}
        assert len(set(root.values())) == len(S)
        assert all(((b + Q * (v + 1)) * j + 1) % p == 0 for j, v in root.items())
        conditions.append((root[k], p))
    N = b + Q * (crt(conditions) + 1)
    assert N >= Q and N * r % Q == 1
    divisors = dict(zip(S, (p for _, p in conditions)))
    for k in indices:
        d = divisors.get(k, gcd(r + k, Q))
        assert 1 < d < N * k + 1 and (N * k + 1) % d == 0
    return r < B, len(S), len(old)


def main():
    rng = Random(34693)
    for y in (7, 11, 13, 17, 19):
        ps = [p for p in range(2, y + 1) if prime(p)]
        Q = prod(ps)
        first = next(k for k in count(1) if prime((Q + 1) * k + 1))
        assert first >= y
        output = [experiment(ps, H, c)
                  for H in (y + 1, int(y * log(y)**2))
                  for c in [[0] * len(ps), [p-1 for p in ps]] +
                  [[rng.randrange(p) for p in ps] for _ in range(128)]]
        shifted = sum(row[0] for row in output)
        improved = sum(s < old for _, s, old in output)
        print(f"y={y:2d} Q={Q:7d} a(Q+1)={first:3d} casos={len(output)} "
              f"desplazados={shifted} con_menos_supervivientes={improved}")


if __name__ == "__main__":
    main()
