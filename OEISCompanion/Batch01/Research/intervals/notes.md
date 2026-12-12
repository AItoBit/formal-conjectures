# A110835 · Sierpiński's hypothesis H1

**Status on 12 December 2026** · The original universal assertion remains unresolved in this investigation. The results below include an unconditional reduction to a narrow band of aligned intervals, an exact connection with H1, and bounds conditional on explicit short-interval statements. No claim of priority is made.

## Statement and source fidelity

The [OEIS definition](https://oeis.org/A110835) and [Lean declaration](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/110835.lean#L67) take the first positive index $m$ for which the closed interval $I(n,m)=[nm,n(m+1)]$ has no prime. The target is $a(n)\ge n$ for all positive integers $n$. The Lean definition of $a$ follows the cited Apache-2.0 source. The exact conjecture is a definition of a proposition, separate from its proved consequences and equivalents.

| Issue | Resolution |
|---|---|
| Existence of a bad index | Take $f=(3n)!$ and $m=f+2$. Every integer $p$ in this interval has a divisor $p-nf$ between $2n$ and $3n$ strictly below $p$. This is also the mechanism in [PR 10202](https://github.com/google-deepmind/formal-conjectures/pull/10202). |
| Meaning of the lower bound | For $n>0$, $b\le a(n)$ iff $I(n,m)$ contains a prime for all $1\le m<b$. This uses existence of a bad index in the reverse direction. |
| $n=1$ | No required positive $m<1$. Bertrand's theorem actually gives $a(n)\ge2$ for every positive $n$. |
| H1 matrix | For $n\ge2$ require a prime in each $(nm,n(m+1)]$ with $0\le m<n$. Row zero contains $2$. For $m=1$ use Bertrand's theorem. For $m\ge2$, $nm$ is composite. These checks give the exact equivalence `target_iff_H1`. |

The top two rows for $n=k+1$ yield primes in both $(k^2,k(k+1))$ and $(k(k+1),(k+1)^2)$ for $k\ge2$. The lower of these rows starts just after $k^2-1$, and all three boundary points are composite. This is the conditional theorem `oppermann_of_target`. In particular, a full proof would imply Legendre's conjecture.

## Reduction to a narrow band

For **every** cutoff $N$ and every predicate on natural numbers, testing that all $I(n,m)$ with $1\le m<n\le N$ contain a witness is equivalent to testing just those with

$$
n-m\le 6\lfloor\sqrt{2n}\rfloor.
$$

The proof changes the width and hence requires the collection of widths up to $N$. One cannot simply test only the final rows at a single fixed width and discard all smaller widths.

For each positive integer $x$ put $k=\lfloor\sqrt x\rfloor+1$ and $t=\lfloor\sqrt{k^2-x}\rfloor$. Then $1\le t<k$ and $t\le\lfloor\sqrt{2k}\rfloor$. Set $i=k+t$ and $j=k-t$. The interval $I(i,j)$ starts at

$$
ij=k^2-t^2=x+\delta,\qquad 0\le\delta\le 2t,
$$

since $k^2-x<(t+1)^2$. Its right endpoint is at most $x+k+3t$.

If $x=nm$ with $n-m>6\lfloor\sqrt{2n}\rfloor$, then $2(k-1)\le n+m$ by the arithmetic-geometric mean inequality. Since $k\le n$, integrality gives $k+3\lfloor\sqrt{2k}\rfloor\le n$. Thus $I(i,j)\subseteq I(n,m)$ with $i<n$ and $i-j=2t\le2\lfloor\sqrt{2i}\rfloor$. A witness for the smaller interval works for the original interval immediately. This argument proves `square_window`, `subinterval`, `rows_iff_band` and `target_iff_band`. It reduces the number of required intervals through width $N$ from order $N^2$ to order $N^{3/2}$.

### Why a deletion argument alone cannot go much further

If $I(i,j)\subseteq I(n,m)$ with $i<n$ and $1\le j<i$, put $s=n-i$ and $d=n-m$. Necessarily $m<j$ by the lower bound on $ij$. Using $i>m+1$, the right endpoint gives $i(j+1)\le(i+s)(m+1)<i(m+1+s)$, so $j+1\le m+s$. Consequently $nm+i\le i(j+1)\le i(m+s)$, or $n+s^2\le s(d+1)$. Completing the square yields $4n\le(d+1)^2$. Thus for $d+1<2\sqrt n$ no smaller aligned interval lies inside this one. For arbitrary predicates this row cannot be dropped, as the predicate of lying outside the row shows. This limitation concerns interval containment alone. It imposes no lower bound on prime-specific algorithms.

## Prime interval implications

Define $B(x)$ as the minimum of $i(j+1)$ over $1\le j<i$ with $ij\ge x$. This minimum exists for each positive $x$ by the square construction. Then the original target holds if and only if every integer interval $[x,B(x)]$ with $x\ge1$ contains a prime. In one direction use the minimizing row. In the other take $x=nm$ and note that $B(nm)\le n(m+1)$ for each admissible row. The quantity $B$ is independent of primality. Since $x\le ij<i^2$, we have $i\ge k$ and the construction also gives

$$ x+k\le B(x)\le x+k+3\lfloor\sqrt{2k}\rfloor. $$

The exact threshold and bounds are formalized by `target_iff_threshold` and `threshold_bounds`.


A prime in $[x,x+\lfloor\sqrt x\rfloor+1]$ for every positive integer $x$ would suffice. Conversely the construction above shows that the OEIS assertion itself would give a prime in $[x,x+k+3\lfloor\sqrt{2k}\rfloor]$ for every such $x$. Thus the leading scale in both statements is $\sqrt x$, with a fourth-root discrepancy. These are implications. Neither prime-existence assertion has been assumed as a new axiom.

## External results and limits

- [Schinzel and Sierpiński, Acta Arithmetica 4 (1958), pp. 185–208](https://doi.org/10.4064/aa-4-3-185-208) is the historical reference identified in Visser. Bibliographic metadata checked.
- [Matt Visser, Sierpiński's Hypothesis H1, arXiv:2512.22413v2](https://arxiv.org/pdf/2512.22413v2), introduction and Theorem 1, reports the range $2\le n\le10\,070\,368\,414$ based on maximal prime gaps. The underlying gap data were not independently certified here. [PR 9977](https://github.com/google-deepmind/formal-conjectures/pull/9977) proposes a related formal statement.
- [Sorenson and Webster, Research in Number Theory 11, 4 (2025)](https://doi.org/10.1007/s40993-024-00589-4) report computational verification of Oppermann through $7.05\cdot10^{13}$ in the published version. This treats the two highest rows and does not cover every row required for H1.
- [Runbo Li, arXiv:2308.04458](https://arxiv.org/pdf/2308.04458), abstract and introduction, states prime existence on $[X-X^{0.52},X]$ for every sufficiently large $X$. Taking $X=n(m+1)$, its length is at most $n$ when $(m+1)^{13}\le n^{12}$. Thus this estimate would yield $a(n)\ge\lfloor n^{12/13}\rfloor$ for all sufficiently large $n$. The transfer is formalized by `lower_bound_of_backward_intervals` with $u=13,v=12$. The analytic prime theorem itself is external. At $X=n^2$ the quoted length is $n^{1.04}$, too large to settle the target by this inclusion. [Li, arXiv:2610.18923](https://arxiv.org/pdf/2610.18923) discusses improvements to trilinear estimates. Its abstract does not supply the square-root interval claim used here.

## Reproducible check

Run `python3 check.py` from the directory containing the script. The sieve of Eratosthenes checks the band through $N=10\,000$ with both endpoints included. It checks 5,626,778 intervals directly and covers 44,368,222 more by containment. It also checks the geometric construction explicitly on all 324,154 distant rows with $n\le1000$. These bounded computations test the reduction and do not improve the larger reported external range.

The remaining task is to find a prime in every near-diagonal interval or to certify a prime-free one. The last row alone imposes a square-root-scale prime interval. A lower bound controlling only a positive fraction of all rows leaves the possibility of exceptions in precisely this band.
