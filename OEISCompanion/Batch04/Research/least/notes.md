# A034693 and A034694 · Two minima for primes in arithmetic progressions

**Status** · The two universal weak bounds are equivalent. The stronger conjecture implies both. Each of the three assertions holds on infinitely many multiples of any prescribed positive integer, even if the least multiplier is prescribed in advance. The universally quantified statements remain unresolved here.

## Statements and sources

Let $u(n)$ be the least natural $k$ such that $nk+1$ is prime, and $P(n)$ the least prime congruent to $1$ modulo $n$. For $n>0$ both exist by the theorem on primes congruent to one. The local formalization keeps the upstream definitions with `Nat.nth` and `sInf`, respectively.

- [A034693](https://oeis.org/A034693) attributes the bound $u(n)<n$ for $n>1$ to Amarnath Murthy (2001), and $u(n)<1+n^{3/4}$ for $n>0$ to Joseph L. Pe (2002). Pe reported a check of the stronger bound up to $10^6$ and the failure of exponent $0.74$ at $n=19$. Mauro Fiorentini subsequently reported verifying the stronger bound through $10^9$ on 23 July 2023. The upstream [Lean statements](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34693.lean) correspond to `OeisA34693.target1` and `target2`.
- [A034694](https://oeis.org/A034694) asks for $P(n)<n^2$ for $n>1$. The [upstream theorem](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34694.lean) credits Thomas Ordowski (2016). Its local name is `OeisA34694.target`.

## Exact reductions

Every admissible prime is $nk+1$ for some $k$, and conversely. Comparing the minima in both directions proves $P(n)=nu(n)+1$ for $n>0$. When $n>1$, the bound $u(n)≤n-1$ gives $P(n)≤n^2-n+1<n^2$. Conversely $u(n)≥n$ would force $P(n)≥n^2+1$. See `link`, `bound_iff` and `targets_iff` in `OeisA34694`.

Since $u(n)≥1$, the stronger assertion is equivalent to $(u(n)-1)^4<n^3$ by strict monotonicity of the fourth power on the nonnegative reals. For $n≥4$, $(n-1)^4≥n^3$ by expanding at $n=4+r$. Thus $u(n)≥n$ is impossible under the stronger bound. Witnesses at $n=2,3$ are $k=1,2$. See `root_bound_iff`, `stronger_iff`, `stronger_implies`.

## Constructing infinite families

Fix positive integers $m,q$. Set $t=q m!$ and $D=∏_{0≤j<m}(jt+1)$. For $j<m$, the number $jt+1$ is coprime to $t$, hence also to $m-j$ since $m-j$ divides $t$. It is then coprime to $(m-j)t$, and hence to $mt+1$. It follows that $mt+1$ is coprime to $mtD$.

Dirichlet's theorem gives arbitrarily large primes $p=mt+1+mtD r$. Put $n=t+tDr$, choosing $p$ large enough for $n>t$ and for any given lower bound on $n$. Then $q$ divides $n$ and $mn+1=p$ is prime. For each $0<j<m$, the integer $jn+1$ has the proper divisor $jt+1>1$. This proves $u(n)=m$. Taking $n$ larger than both $m$ and $(m-1)^4$ proves all three bounds. See `prescribed_multiple` and `simultaneous`. The construction selects $n$ in a progression depending on $m$ and $q$. It gives no control over a preassigned $n$.

## Analytic context

Hiroshi Mikawa, [*On primes in arithmetic progressions*](https://doi.org/10.21099/tkbjm/1496164216), Tsukuba J. Math. 25 (2001), 121–153, as restated in [*On binary cyclotomic polynomials*, Lemma 6](https://www.imo.universite-paris-saclay.fr/~etienne.fouvry/BinaryCyclotomicPolynomials.pdf), gives $P(n)≪_L n^L$ outside an exceptional set of density zero for fixed $L>32/17$. Taking $L=19/10$ proves the weak bounds for almost all $n$. This still permits infinitely many exceptions and the threshold $32/17$ exceeds $7/4$. Xylouris's [*On Linnik's constant*](https://arxiv.org/abs/0906.2749) gives an example of a uniform bound, with exponent $5.2$ in that paper. This exponent exceeds both targets. These analytic comparisons are external to the Lean proofs.

## Reproducible finite check

The check through $2×10^6$ is an independent replication within the published OEIS range. Run `python3 check.py` in this directory. The script enumerates increasing candidate multipliers, omitting only odd $k$ for odd $n>1$, where $nk+1$ is even and at least four. A sieve covers primes up to $60{,}000{,}000$. For larger candidates a guarded trial division tests all primes up to the square root. All comparisons use integers. See `check.txt`.

All $1≤n≤2{,}000{,}000$ pass the strong test. All $2≤n≤2{,}000{,}000$ pass both weak tests. The maximum of $(u(n)-1)^4/n^3$ is $6561/6859$ at $n=19$, where $u(n)=10$ and $P(n)=191$. Here $9^{100}≥19^{74}$, so the reduced exponent $0.74$ fails. The maximum multiplier is $192$, first at $n=1{,}415{,}551$. This finite computation is separate from the deductive proofs.
