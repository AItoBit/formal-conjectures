# Murthy's prime representations · A109908 and A109909

**Partial results, 12 December 2026.** The two targets ask for a prime at every input n > 3. The theorems below produce infinitely many inputs with prescribed behavior. They leave the universal existence question unresolved.

## One existential statement

Write F(n,j) = j(n−j)−1. For 1 ≤ j < n, reflection j ↦ n−j preserves F and puts at least one of each pair in the lower half. For n > 3 the product is at least n−1, so natural subtraction is exact. The supremum of an empty finite set of natural numbers is zero. Every prime is positive. Thus both the maximum over the lower half and the count of distinct prime values over the full range are positive precisely when a prime witness exists in the lower half. The equivalences in `Murthy.max_iff` and `Murthy.count_iff` include empty ranges. See the [related PR](https://github.com/google-deepmind/formal-conjectures/pull/10205). The proof here is independent of that code.

At n = p+2 for any prime p, the first candidate is p. Conversely there can be arbitrarily many failures before a successful first candidate. For example the first four values at n = 10 are 8, 15, 20, 23.

## Prescribing the first witness

**Lean theorems** · `prescribe_first`, `prescribe_mod`, `infinitely_many_first` and `delayed_in_every_progression`.

Fix any positive r. There are infinitely many n > 3 with first successful index exactly r. For r ≥ 4, we can simultaneously force n ≡ r modulo any specified q > 0.

Take M = q·(r²)! and n = r + Mu with u large. For 1 ≤ j < r set d = j(r−j)−1. The identity

$$j(r-j)=(r-1)+(j-1)(r-j-1)$$

gives r−2 ≤ d ≤ r², so d ≥ 2 and d divides M. Now F(n,j) = d + jMu is strictly larger than d and divisible by d. At the desired index F(n,r) = rMu−1. Dirichlet's theorem for the reduced class −1 modulo rM supplies arbitrarily large prime values. Take u large enough to ensure 2r ≤ n and any prescribed lower bound on n.

The general construction in Lean takes n = b + mt. Its r-th value is F(b,r)+rm·t. The allowed seed has b > r, a reduced residue for this last progression, and a nontrivial common divisor of m and F(b,j) at each earlier j. Each common divisor is proper for t > 0. For r ≥ 4 take b = r+M, m = M. The three small cases are as follows.

| r | b | m | Earlier divisors | Progression at r |
|---|---|---|---|---|
| 1 | 2 | 1 | None | t |
| 2 | 5 | 3 | 3 | 5 + 6t |
| 3 | 20 | 21 | 3 and 7 | 50 + 63t |

The proof uses Mathlib's `Nat.forall_exists_prime_gt_and_modEq`, with the modulus and coprimality checked explicitly. For arbitrary a, q > 0 and K ≥ 0, choose r = a + q(K+4). Then r ≥ 4 and r > K. We obtain infinitely many n ≡ a mod q with both sequence values positive but no successful index up to K. The Lean theorem also allows a = 0. This rules out arguments that always select a witness among a fixed number of initial candidates, even separately on a finite partition into residue classes.

## A further paper argument for many prime values

**Mathematical argument only.** This part uses a published version of the Maynard–Tao theorem on linear forms and has no Lean formalization in this package. The earlier formal theorems do not use this argument.

For any fixed m ≥ 2, K ≥ 0, a ≥ 0 and q ≥ 1, infinitely many n ≡ a mod q have no prime value at positions 1 through K and at least m **distinct** prime values at other positions.

Choose a sufficiently large number t of forms as in the Maynard–Tao theorem in [Banks, Freiberg and Turnage-Butterbaugh, p. 261](https://doi.org/10.4064/aa167-3-4). Choose b ≥ K+4 with b ≡ a mod q. Let D be a positive multiple of q, t! and every F(b,j) for 1 ≤ j ≤ K, enlarged so D > K. Put n = b+Dx. Every initial F(n,j) is composite for x ≥ 1 by the same proper-divisor argument. With jᵢ = iD, take the integer linear forms

$$L_i(x)=j_i D x+j_i(b-j_i)-1,\qquad 1\le i\le t.$$

For each prime dividing D the forms are all −1 modulo that prime. Every other prime exceeds t, so every slope is invertible modulo it and at most t residues are forbidden. This proves admissibility. The slopes are positive. The ratios of intercept to slope are (b−jᵢ−1/jᵢ)/D, strictly decreasing with i because j+1/j increases strictly on positive integers. Thus all pairwise determinants are nonzero. If desired translate x by a fixed integer to make every intercept positive without changing either property.

The theorem supplies infinitely many x yielding at least m primes. For all sufficiently large x we have 2tD ≤ n. The values at the chosen positions are distinct because F(n,j+1)−F(n,j) = n−2j−1 is positive for j < ⌊n/2⌋. This proves the stated claim. The application needs the general linear-forms theorem, not the consecutive-primes corollary for forms of equal slope. See also [Ford, Lemma 2](https://academic.oup.com/imrn/article/2022/5/3561/5896974). The construction chooses n after specifying the family. It gives no control over every single n.

## Testing the purported full proof

[OEIS A109908](https://oeis.org/A109908) and [A109909](https://oeis.org/A109909) record checks through 10⁹ by Mauro Fiorentini. We did not reproduce that range. A109909 links the [2024 Niu–Zhang preprint](https://www.researchgate.net/publication/383734495_On_Two_Conjectures_of_A_Murthy). Section 3, equation (3.2), requires a counting identity. At n = 1002, p = 59 and p = 941 both yield the prime 56519. The sum counts the two positions separately. The other side counts each odd prime only once. See `MurthyAudit.collision`, `nonempty_remainder`, `strict_overcount`, and [the independent analysis](../referee/audit.md) for the full argument. The numerical excess of five comes from a separate exact sieve. The optimization step is also obstructed by completing the square, an issue also discussed in [an earlier public audit](https://github.com/Kuberwastaken/c5-k4/blob/main/results/expansion/live-search-2026-08-14/oeis-a109908-a109909-development/theory-and-prior-claim-audit.md).

## A second formal obstruction to the preprint’s argument

The standalone file [Minimum.lean](../../Minimum.lean) proves the precise minimum of (2.2) under (2.3) and (2.4) in Section 2. Here ℓ > 0 is the dimension of each of the vectors x and y, r ≥ 0 is the dimension of u, and P > 0 is the count denoted by π(D). For any real y,

$$\sum_i (y_i^2+y_i)=\sum_i(y_i+1/2)^2-\ell/4.$$

Set every coordinate of y equal to −1/2, every coordinate of u equal to zero, and every coordinate of x equal to $t=\sqrt{(P+r)/\ell+1}-1/2$. Then $t^2+t=(P+r)/\ell+3/4$. Substitution into the second constraint gives $P+r+\ell$. With $z=(\ell t^2+\ell/4)/P$, the first constraint also holds. This proves that the minimum of the real relaxation is exactly $-\ell/4$, contradicting the asserted positive minimum. This feasible point differs from the sparse x vector used in the independent review. Neither construction makes a claim about the minimum over prime indicators alone.

## Remaining question

The missing step is still to exclude an exceptional n with every candidate composite. A complementary search would have to certify compositeness at every j ≤ n/2 for such an n. A fixed list of trial primes cannot suffice for arbitrarily large n. Taking j equal to their product gives F(n,j) congruent to −1 modulo each of them once 2j ≤ n.
