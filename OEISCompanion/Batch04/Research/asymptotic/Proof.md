# The least prime multiplier, OEIS A034693

Write $a(n)=\min\{k\ge 1:nk+1\ \text{is prime}\}$ for $n\ge 1$. The [OEIS entry](https://oeis.org/A034693) records an upper bound conjectured by Ordowski in 2014 and a counterconjecture by Greathouse in 2016.

**Claim.** For every real $C$ and every $N$ there exists $n\ge N$ with $a(n)>C\log n\log_2 n$, where $\log_j$ is the $j$-fold iterated natural logarithm. This proves Greathouse's counterconjecture and rules out Ordowski's big-O estimate.

**Inputs.** We use two auxiliary results in OpenAI's [Lean proof of *Improved Long Gaps Between Primes*](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean), corresponding to [Sections 3 and 4 of the paper](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf). The prime-gap theorem alone would not suffice. The key is that the simultaneous-roots lemma allows arbitrary injective systems of residues.

For sufficiently large real $x$, put $Q=\prod_{p\le x}p$. There are positive constants $\eta,\delta$ such that the following hold.

* By [`eventually_covering_residues`](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L4286), some residues $c_p\bmod p$ for primes $p\le x$ cover all but at most $\delta x$ of $1,\ldots,H$. The length estimate in [`eventually_coverLength_bounds`](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L4229) gives

  $$H=\left\lfloor\eta x(\log x)^2\log_3 x/(\log_2 x)^2\right\rfloor,\qquad x<H\le x(\log x)^2.$$

* The hypothesis of [`eventually_simultaneous_roots`](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L3480) permits any nonempty set $S$ of size at most $\delta x$. For each auxiliary sieve prime $p$, prescribe an injection $\rho_p:S\to\mathbb F_p$. The lemma supplies an integer $0\le u<\lfloor e^x\rfloor$ such that for each $k\in S$ some auxiliary prime $p$ satisfies $u\equiv\rho_p(k)\pmod p$. The sieve cutoffs [`sieveZ_lower`](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L3387) and [`eventually_sieveY_lt_primorial`](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L3544) give $H<p<Q$ for every such prime.

**Moving the starting point to a unit (`cover_from_unit`).** By CRT choose $B\ge Q$ such that $B\equiv-c_p\pmod p$ for each $p\le x$. The integer $B$ need not be a unit modulo $Q$. Let $r$ be the greatest positive integer at most $B$ coprime to $Q$, and set

$$S=\{1\le k\le H:\gcd(r+k,Q)=1\}.$$

For $k\in S$, maximality gives $r+k>B$, so $1\le r+k-B\le H$. This index avoids all the covering residues because $r+k$ is coprime to $Q$. The map $k\mapsto r+k-B$ is injective, giving $|S|\le\delta x$.

**Reciprocal roots (`exists_reciprocal_roots` and `short_products`).** Choose $0\le b<Q$ with $br\equiv 1\pmod Q$. We seek $n=b+Q(u+1)$. If an index $1\le k\le H$ lies outside $S$, then some prime $p\mid Q$ divides $r+k$, hence $nk+1$, with $p\le Q\le n<nk+1$. For $k\in S$ use

$$\rho_p(k)=-(b+Q+k^{-1})/Q\qquad\text{in }\mathbb F_p.$$

The roots are well defined and distinct for each auxiliary prime, since $1\le k\le H<p$ and $p\nmid Q$. Simultaneous roots gives one $u$ for which each $k\in S$ has some auxiliary prime $p$ with $b+Q(u+1)\equiv-k^{-1}\pmod p$. Then $p\mid nk+1$ and $p<Q\le n<nk+1$. Use $u=0$ if $S$ is empty. Consequently $a(n)>H$.

**Comparison (`eventually_high_a`, `cover_dominates` and `targets_of_cover`).** Since $\lfloor x\rfloor\le Q\le4^{\lfloor x\rfloor}$, we have $n\to\infty$ and $n<Q(1+e^x)\le e^{8x}$. Thus $\log n\log_2 n\le 16x\log x$. For large $x$ we have $(\log_2 x)^2\le\log x$ and $H\ge(\eta/2)x\log x\log_3 x$. The ratio $a(n)/(\log n\log_2 n)$ therefore exceeds $(\eta/32)\log_3 x$, which tends to infinity.
