# A017666 — practical reduced denominators

**Status.** Partial. Coleman's implication for all positive integers remains open. The equivalence to absence of odd multiperfect numbers is prior work by LainsNL. The accompanying file gives a direct derivation, an obstruction for each eligible divisor, and sufficient conditions in terms of the cancelled factor. No priority claim is made.

## Statement and notation

Let $P(m)$ mean that $m>0$ and every integer in $[0,m]$ is a sum of distinct positive divisors of $m$. Set $g=\gcd(n,\sigma(n))$ and $d=n/g$ for $n>0$. The target is $P(d)\Rightarrow P(n)$. The value $a(0)=1$ is kept in the definition. Zero is excluded from the theorem.

## Local obstruction and bounds

1. For practical $m$, each prefix of its ordered divisors represents every value up to its own sum. Induct on the cutoff. When adding a divisor $b$, a desired sum less than $b$ already uses only smaller divisors by practicality and positivity. Otherwise subtract $b$ and use the previous prefix. This proves full coverage through $\sigma(m)$.
2. If $1\le b\le\sigma(m)+1$, then $mb$ is practical. Divide each desired value $x\le mb$ by $b$. Represent the remainder by divisors of $m$, and represent the quotient by divisors of $m$ scaled afterwards by $b$. Each member of the first set is less than $b$, and each member of the scaled set is at least $b$.
3. Suppose $n=qt$, $d\mid q$, $P(q)$ and $\neg P(n)$. Pick the greatest practical divisor $m\mid n$ divisible by $q$. Write $n=mr$. Every divisor $b>1$ of $r$ exceeds $\sigma(m)+1$ by step 2 and maximality. Thus $r>1$ is odd and coprime to both $m$ and $\sigma(m)$. Since $q\mid m$ and $d\mid m$, we have $r\mid t$ and $r\mid g$. Hence $r\mid\sigma(n)=\sigma(m)\sigma(r)$ yields $r\mid\sigma(r)$. All its nontrivial divisors are at least $B=\sigma(q)+2$. This is `obstruction_of_practical_divisor`.
4. Taking $q=d$ gives the known equivalence. For the reverse example, an odd multiperfect $r>1$ has denominator one and cannot represent two as a sum of distinct divisors.
5. Such an $r$ cannot be squarefree. Its largest prime $p$ would have to divide $\prod_{\ell\mid r,\ \ell\text{ prime}}(1+\ell)$. For $\ell<p$ both primes are odd so $1+\ell<p$, and $p$ does not divide $1+p$. In particular squarefree $g$ suffices for the target (`of_squarefree_gcd`).
6. Write $r=p^2u$ with $p$ prime. Then $u>1$, since $p$ does not divide $1+p+p^2$. Both $p$ and $u$ are at least $B$, giving $t\ge r\ge B^3$. Thus $t<B^3$ suffices (`of_small_quotient`). Taking $q=d$ gives `of_small_gcd`. If $g=2^k t$, repeated doubling preserves practicality and $q=d2^k$ is eligible. The improved test is
   $$
   t < (\sigma(d2^k)+2)^3 \quad\Longrightarrow\quad (P(d)\Rightarrow P(n)).
   $$
   The theorem `of_small_odd_part` allows any such decomposition, including the one with odd $t$.

A universal proof would in particular rule out odd perfect numbers. The bounds above leave potential odd multiperfect inputs with $d=1$ and large odd $g$ untreated.

## Independent finite checks

Run `python3 check.py`. The script sieves prime factors and applies the Stewart–Sierpiński criterion, independently checking it against literal subset sums through 2,000. Through $10^6$ there are 6,484 inputs with practical reduced denominator. The squarefree condition covers 2,011 and the basic cubic bound covers 6,465. The strengthened cubic test with all powers of two folded into the denominator covers all 6,484. Counts overlap. These are reproducible computations, not a Lean proof of the finite range. See `checks.txt`.

## Provenance and reading

- [Formal Conjectures, OEIS 17666](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/17666.lean) supplies the exact statement and the attribution to Jaycob Coleman. The definitions follow that source, its [5153 dependency](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/5153.lean) and the project's subset-sum definition. The finite-set construction adapts Batch 03's practical-number development. The prime-power sum computation follows the elementary method used in Batch 02's MultiPerfect file.
- [OEIS A017666](https://oeis.org/A017666), [A005153](https://oeis.org/A005153), [A007691](https://oeis.org/A007691). The problem statement was checked against the repository snapshot.
- LainsNL, [Coleman Equivalence](https://github.com/LainsNL/oeis-a017666-coleman-equivalenc), especially the README, `Challenge.lean` and `ColemanEquivalence/Core.lean`. LainsNL’s `counterexample_canonical_split` already extracts an odd multiperfect factor with large prime factors from the Stewart characterization. Here one may prescribe any practical divisor divisible by the denominator and use maximality directly, which leads to the explicit cubic tests. Upstream cites [PALOMAR-2026-12-06-000036](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000036&version=1). The author's separate build was not replayed. This file does not import those proofs.
- Andreas Weingartner, [Practical numbers and the distribution of divisors](https://arxiv.org/abs/1405.2585), §1. The computation uses the characterization recalled in the introduction. The Lean proof derives the extension property directly from subset sums.
- Y.-G. Chen and C.-E. Tang, [Improved upper bounds for odd multiperfect numbers](https://doi.org/10.1017/S0004972713000488), Theorem 1.1. Their upper bounds depend on the number of distinct prime factors. Here the lower bound depends on the divisor sum of a practical divisor. The paper's estimates are background only.
