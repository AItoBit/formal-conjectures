# A037274 — How fast would a divergent home-prime orbit grow?

The universal conjecture remains open in this work. A trajectory is
$x_0=n\ge2$, $x_{i+1}=S(x_i)$, with $S$ the decimal concatenation of the
ascending prime factors with repetitions. A prime is a fixed point.
Write $D(b)=10^{\#\text{decimal digits of }b}$ for $b>0$.

## Background and sources

- [OEIS A037274](https://oeis.org/A037274) tabulates the home primes.
  [A037271](https://oeis.org/A037271) counts steps for composite seeds.
  [A056938](https://oeis.org/A056938) records the trajectory starting
  $49\to77\to711\to3379\to31109$. An unfinished factorization supplies
  no evidence of nontermination by itself.
- M. Herman and J. Schiffman, [Investigating Home Primes and Their Families](https://doi.org/10.5951/mathteacher.107.8.0606),
  *Mathematics Teacher* **107** (2014), 606–614. Bibliographic reference
  checked against [OEIS](https://oeis.org/A037271/internal).
- N. Zoller, [Home Primes and Foreign Primes](https://pillars.taylor.edu/acms-2015/23/),
  ACMS 2015, [proceedings](https://acmsonline.org/home2/wp-content/uploads/2016/03/ACMS-2015-Proceedings-1.pdf#page=134).
  The distinction between the two orders of concatenation matters in the
  counting argument below.
- [MathWorld](https://mathworld.wolfram.com/HomePrime.html) gives the
  conjecture and examples. Probabilistic heuristics cannot establish a
  universal deterministic assertion about these particular orbits.

The arguments below are independent derivations. No priority claim is made.

## Results formalized in the Home section of OEIS.lean

Every prime $b$ satisfies $D(b)\ge b+3$. The two larger possible final
values $D(b)-1$ and $D(b)-2$ are composite, being divisible by 3 and 2
respectively. For composite $n=abT$, let $a,b$ be the first two prime
factors and $T$ the product of the remaining list, with empty product 1.
Appending a positive block multiplies the prefix by at least that block.
Consequently
$$
 S(n)\ge (aD(b)+b)T\ge n+(3a+b)T.
$$
Squaring and using $(3a-b)^2\ge0$ and $T\ge1$ gives
$$
 (S(n)-n)^2\ge 12abT^2\ge12n.
$$
The gap is strictly positive. The largest possible **integer** coefficient
is 12 because $S(21)=37$ and $16^2<13\cdot21$.

With at least three factors, $a\le b$ and $a\le T$ by sorting.
Consequently $a^2\le bT$ gives $n^2=a^2(bT)^2\le(bT)^3\le(S(n)-n)^3$.
This stronger estimate is the first step of the counting argument below.

If $x_k$ is composite then all preceding terms are composite and $n\ge4$.
Inductively $x_i\ge n+2i(i+2)$ through step $k$. Indeed
$12(4+2i(i+2))>(4i+5)^2$, so the integral gap at $i$ is at least $4i+6$.
After reaching any prime the orbit is constant and eventually violates
this lower bound. Thus reaching a prime is equivalent to
$\exists k,\ x_k<n+2k(k+2)$. This excludes nontrivial cycles while
leaving unbounded trajectories as the sole possible counterexamples.

## Further paper result, outside the Lean certificate

**Sharp integer remainder.** In fact $(S(n)-n)^2\ge12n+1$ for every
composite $n$, with equality only at $n=14$. The difference from $12n$
is at least
$$
 12abT(T-1)+(3a-b)^2T^2.
$$
The second summand is positive because $b$ is prime and $3a$ is composite.
Equality at 1 forces $T=1$ and $|3a-b|=1$. Then $a=2$ or $b=2$ by
parity, hence $a=2$ by ordering and $b\in\{5,7\}$. Direct evaluation
gives $S(10)=25$ and $S(14)=27$, leaving exactly $14$.

**Claim.** Uniformly in the starting value, an orbit remaining composite
through index $k\ge2$ has
$$
 x_k\gg \frac{k^3}{(1+\log k)^9}.
$$
Here the implied constant is absolute. The following proof only counts
composite terms, so it applies to every finite composite prefix.

Fix $N\ge2$ and count the terms in $[N,2N)$. Put $L=N^{2/3}$.
The terms increase strictly. At most $1+N/L$ increments starting in this
interval are at least $L$, allowing one last increment out of the interval.
Call the other increments small.

A small increment starts at a semiprime. In fact, for $n=abT$ as above
the gap is at least $bT$. A third factor would give $T\ge b$, hence
$a\le b\le\sqrt{bT}$ and $n\le(bT)^{3/2}<L^{3/2}=N$, impossible.
For a small step write $B=D(b)$ and $s=B-b$. Then
$$
   n=ab,\qquad S(n)=(a+1)B-s,\qquad a s+b<L.
$$
In particular $b<L$, $a>N/L=\sqrt L$, $0<s<L/a<\sqrt L$, and
$s<LB/N$ since $a\ge N/b>N/B$. Also $B=b+s<L$.

Consider consecutive small increments with both inputs in the interval.
Use primes $a',b'$ and symbols $B',s'$ for the second input.
First count pairs with $B'\ge B$. Both are powers of ten, so $B\mid B'$.
The identity $(a+1)B-s=a'(B'-s')$ yields
$$
 a's'=tB+s,\qquad 0\le t<L/B,
$$
as $0<s<\sqrt L<a'\le a's'<L$.
For each fixed pair $B,B'$ the number of choices for $s,t$ is at most
$(LB/N)(1+L/B)\le 2L^2/N$. Each choice recovers at most one input.
Indeed $tB+s<L$ has at most one prime divisor exceeding $\sqrt L$.
This determines $a'$, then $s'$, $b'=B'-s'$, $a$ from
$(a+1)B=a'b'+s$, and $b=B-s$. Since input values never repeat,
there are $O(N^{1/3}(1+\log N)^2)$ such pairs.

Split the small steps into runs at large steps and at the pairs just
counted. Within each remaining run $B$ decreases strictly among at most
$O(1+\log N)$ powers of ten. Including large steps, the total is
$O(N^{1/3}(1+\log N)^3)$ terms. Summing over dyadic intervals up to $x_k$
is bounded by a geometric series times $(1+\log x_k)^3$, yielding
$k+1\ll x_k^{1/3}(1+\log x_k)^3$. If $x_k\ge k^3$ the claim follows
directly. Otherwise $\log x_k<3\log k$, giving the stated bound.

The proof bounds how slowly an infinite orbit could grow. It supplies
no obstruction to faster growth.

## Finite verification

Run `python3 check.py` in this directory. The standard-library script
uses a least-prime-factor sieve and exact trial division, with string
concatenation independent of the arithmetic implementation in Lean.

- For $2\le n\le10^6$ the 921,501 composites satisfy the gap bound and
  the 78,498 primes are fixed. All 711,466 inputs with at least three
  factors satisfy the cubic bound. The minimum observed squared gap divided
  by $n$ is $3960100/330007=12+16/330007$, attained at
  $330007=331\cdot997$, $S(n)=331997$. This finite minimum leaves the
  optimal real coefficient undetermined.
- Of 9,999 starting values from 2 through 10,000, exactly 5,578 reached
  primes while values remained at most $10^8$. The other 4,421 hit
  the computational cutoff. The cutoff even excludes the known home prime
  of 8, illustrating why these counts cannot estimate nontermination.
- A separate test exhibits two consecutive small steps at $N=10^9$.
  Starting at $11117\cdot99929=1110910693$, one obtains
  $11119\cdot99991=1111799929$, then $1111999991$. The data
  $(B,B',s,t)=(100000,100000,71,1)$ recover the two inputs via the
  unique large prime divisor $11119$ of $100071=9\cdot11119$.
