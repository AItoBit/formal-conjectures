# Exponential sequences in batch 01

Both original targets remain unresolved here. The source revision is [9c07ad1](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS). The Git blobs at the default branch matched both pinned source files on 12 December 2026. They were `15f0410f29029725f8425609ad3578bc1337c834` for A119563 and `6d796d4ab5897909d1bc8c37d62d792a372b7b36` for A007013. The modules repeat the relevant definitions in their original namespaces and express the questions as closed propositions called `target`. The partial theorems do not assume these propositions. The checks below use natural numbers, with indexing starting at zero.

## A119563 · Composite terms with arbitrarily large least prime factors

[OEIS A119563](https://oeis.org/A119563) and [the Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/119563.lean) ask whether infinitely many indices give prime values of
\[
A(n)=2^{2^n}+2^n-1.
\]
There is no truncation issue in the natural subtraction. The sum before subtraction is at least two. [PR 10242](https://github.com/google-deepmind/formal-conjectures/pull/10242) gives finite-prime avoidance along multiples of a factorial. The argument below rederives the needed case and shows exactly why it cannot certify primality.

**Partial theorem in RoughComposites.lean.** For every nonnegative integer \(B\) there exist positive integers \(n,d\) and a prime \(p>B\) congruent to 3 modulo 4 such that for every \(t\ge0\), the number \(A(n+dt)\) is composite, has least prime factor greater than \(B\), and is divisible by \(p\). In particular infinitely many composite terms evade any prescribed finite trial-division sieve.

1. If \(B!\mid j\) and \(j\ge2\), then \(A(j)\equiv3\pmod4\). Any odd prime \(q\le B\) satisfies \(q-1\mid j\), so \(2^j\equiv1\pmod q\). Thus \(A(j)\equiv2^{2^j}\not\equiv0\pmod q\). These are `mod_four` and `avoids`.
2. Put \(r=2B!\). Since \(A(r)\equiv3\pmod4\), one of its prime factors \(p\) is congruent to 3 modulo 4. Otherwise all of its odd prime factors would be 1 modulo 4. The proof of `three_factor` uses induction on the integer. Part 1 implies \(p>B\).
3. Write \(p-1=2m\) with \(m\) odd. For any shift \(s\) divisible by \(p-1\) and \(\varphi(m)\), Fermat gives \(2^{r+s}\equiv 2^r\pmod p\) and Euler gives \(2^s\equiv1\pmod m\). Multiplying the latter congruence by \(2^r\) supplies an additional factor of two in the modulus because \(r>0\). Hence \(2^{r+s}\equiv2^r\pmod{p-1}\), so the outer powers of two also agree modulo \(p\). Therefore \(p\mid A(r+s)\). This proves `lift_factor`.
4. Take \(d=B!(p-1)\varphi(m)(p+1)\) and \(n=r+d\). Then \(s=d(t+1)\) works for all \(t\ge0\). The condition \(d>p\) guarantees \(p<A(r+s)\), while \(B!\mid r+s\) ensures every prime factor exceeds \(B\). These are `rough_composite_progression` and `infinitely_many_rough_composites`.

For a small example, \(7\mid A(5)\). The lift at \(p=7\) applies to every shift divisible by six, so \(7\mid A(5+6t)\). These terms all exceed seven. The finite experiment in `check_factors.py` detects exact proper factors at 5,706 of the 8,188 indices from 5 through 8,192 using trial primes at most 2,000. The other 2,482 indices have unknown status **from this test**. The script independently verifies every detected divisor by reducing the outer exponent modulo the prime minus one.

**Gap.** The constructed progression depends on the sieve bound. It neither covers every sufficiently large index nor identifies an unbounded family of prime terms. Ruling out all prime divisors only up to a fixed bound cannot certify primality. A route to proving infinitude would need, for unboundedly many indices, control of all possible proper prime divisors up to the square root or another sufficient primality criterion. To refute infinitude one would need a mechanism forcing compositeness at every sufficiently large index. The avoidance result rules out any fixed finite covering by prime divisors.

## A007013 · A restriction on every prime factor, with no primality assumption on prior terms

[OEIS A007013](https://oeis.org/A007013) and [the Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/7013.lean) ask if every \(C_n\) is prime, where \(C_0=2\) and \(C_{n+1}=2^{C_n}-1\). All terms are at least two, so natural subtraction agrees with ordinary subtraction. [PR 10201](https://github.com/google-deepmind/formal-conjectures/pull/10201) addresses base-two pseudoprimes and propagation of compositeness. [MathWorld](https://mathworld.wolfram.com/Catalan-MersenneNumber.html) and OEIS report the status of \(C_5\) as unknown. No conclusive update emerged in the targeted search.

**Partial theorems in CatalanFactors.lean.** Write \(L_n\) for the least prime factor of \(C_n\). For all \(n\ge1\),
\[
L_{n+1}\ge 2 L_n+1.
\]
In particular \(L_{n+1}\ge 2^{n+2}-1\) for \(n\ge0\). This lower bound holds even if composite terms occur.

1. Positive-index terms are odd. For \(i<j\), the identity \(\gcd(2^u-1,2^v-1)=2^{\gcd(u,v)}-1\) reduces coprimality by decreasing both indices until the smaller index is zero. The base case uses \(C_0=2\) and oddness. This proves `coprime_terms`.
2. Take any prime \(p\mid C_{n+1}\). Then \(p\) is odd and divides both \(2^{C_n}-1\) and \(2^{p-1}-1\) by Fermat. Put \(g=\gcd(C_n,p-1)\). The same gcd identity shows \(p\mid 2^g-1\), forcing \(g>1\). As \(g\mid C_n\), it is odd. Thus \(2g\mid p-1\) and \(g\ge L_n\). This proves `factor_constraint`, and taking the least such \(p\) gives `minFac_growth`. Induction starting at \(C_1=3\) gives `exponential_lower`.
3. If \(C_n\) is prime, \(g=C_n\), so \(2 C_n\mid p-1\). Mathlib's Lucas–Lehmer certificate establishes that \(C_4=2^{127}-1\) is prime. Hence every prime divisor of \(C_5\) satisfies \(340282366920938463463374607431768211454\mid p-1\). These are `prime_predecessor`, `c4_prime` and `c5_divisor`.

**Failed approaches.** The primality of a Mersenne number alone does not imply primality of the Mersenne number at that exponent. The prime \(8191=2^{13}-1\) gives \(338193759479\mid2^{8191}-1\), an exact proper divisor. The exponent 8191 does not occur in this sequence. A second misleading candidate is the factor reported by William Hu in [the OEIS comments](https://oeis.org/A007013/internal) for the number with a plus sign. The script checks that the corresponding modular power is minus one, so this factor cannot divide \(C_5\).

**Gap.** The restriction \(p=2kC_4+1\) leaves a huge range of admissible factors. The bound on \(L_n\) still permits composite terms. A single verified nontrivial divisor of \(C_5\) would give a negative answer. A proof that \(C_5\) is prime would still leave the entire subsequent tail.

## Literature and reproducibility

- A. Rotkiewicz, [On pseudoprimes having special forms and a solution of K. Szymiczek’s problem](https://dml.cz/handle/10338.dmlcz/137472), Theorem 4, pp. 68–69. The relevant pages discuss Catalan's question and establish the pseudoprime-tail dichotomy. The article numbers the initial 2 as the first term. The present report numbers it zero.
- P. Ribenboim, [The Little Book of Bigger Primes](https://doi.org/10.1007/b97621), p. 82. The Keller factor used above is independently checked by modular arithmetic. The number in the text extraction from Rotkiewicz's p. 68 has an extra digit and fails the modular check.
- H. Evans, J. Harrington, K. Heiney and M. Wieczorek, [Generalized Sierpiński and Riesel numbers of the form tbᵗ+α](https://arxiv.org/abs/2508.05942). The abstract concerns different exponential families. The covering method is relevant as a comparison, and its conclusions do not transfer to A119563.
- Searches of the source repository used the sequence names and identifiers, with both open and closed PRs included. These searches and the indicated paper passages are a targeted review, not exhaustive coverage. No priority claim is made for the partial results.

Run `python3 check_factors.py` in this directory to reproduce `check_factors.txt`. The finite search has no probabilistic step. Lean files use focused imports in the parent project's pinned Mathlib environment. Each file prints the axiom dependencies of its main theorems.
