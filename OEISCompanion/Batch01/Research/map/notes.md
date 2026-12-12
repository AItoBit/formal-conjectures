# A087207 · Iterating the binary code of prime divisors

**Partial results, 12 December 2026.** The universal conjecture remains unresolved here. A separate assertion about visiting a prime in the OEIS comments has a counterexample.

## Exact target

[Lean source at the indexed revision](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/87207.lean#L65) and [OEIS A087207](https://oeis.org/A087207).

For a natural number n, let a(n) sum 2^(π(p)−1) over **distinct** prime divisors p, where π counts primes up to and including p. The Lean definition uses the support of the factorization, so 0 and 1 both map to 0. The target quantifies over all n and asks for some nonnegative number of iterations depending on n that reaches 0. The zero input can take zero steps.

The OEIS comment dated June 2017 also proposes that each input which is neither prime nor a power of two should eventually visit a prime. **25 → 4 → 1 → 0 → 0** disproves that assertion. In fact 25 = 5², π(5) = 3 and the only prime dividing 4 is 2. This example reaches zero, as the original conjecture requires. The Lean theorem `avoids_primes_25` checks the exclusions on 25 and the absence of primes at every iterate.

## A sharp bound on a family with unbounded inputs

If all prime divisors of n lie among any four consecutive primes, seven iterations suffice. The prime divisors may have any positive multiplicities, and any of those four primes can be missing.

1. For a block of w consecutive prime ranks m+1 through m+w, remove the common factor 2^m from the sum. Each remaining exponent is a distinct integer from 0 through w−1 because π is injective on primes. The resulting number c is bounded by the sum of these w binary place values. Consequently a(n) = 2^m c with 0 ≤ c < 2^w. This is `window_mask`.
2. For every e ≥ 1, the numbers 2^e c and 2c have identical prime divisors. At c = 0 both also have identical empty factorization supports. Thus a(2^e c) = a(2c), checked by `collapse_two`.
3. For all c from 0 to 18, the sixth iterates of c and 2c are zero by finite kernel computation. Step 2 extends the bound to every 2^e c. This yields `mask_terminates`.
4. Taking w = 4 gives c ≤ 15. The first step followed by those six steps proves `four_ranks_terminate`. The input 231 = 3 · 7 · 11 lies in the four ranks 2,3,4,5. Its trajectory is **231 → 26 → 33 → 18 → 3 → 2 → 1 → 0**. Since zero is fixed, the sixth iterate being 1 proves sharpness. See `seven_is_sharp`.

For w = 5, finite computation handles all c from 0 through 31 when m = 0. For m > 0 only c = 19 and c = 31 are left out of this argument. Thus `five_ranks_alternatives` proves the seven-step bound or identifies one of two explicit exceptional forms for a(n).

## Equivalent residual problem

The original conjecture is equivalent to termination for **2c where c is odd and either c = 19, c = 31 or c ≥ 33**. The implementation uses c ≥ 32 with the oddness hypothesis. Indeed, every odd input maps to an even number, since the rank of each of its prime divisors is at least two. For a positive even input, extract its full power of two, apply step 2, and use the finite checks for the discarded cofactors. The reverse implication follows by specialization. These are `two_dvd_of_odd` and `target_iff_residual`.

The first case 38 already illustrates the difficulty. The first three steps are 38 → 129 → 8194 → 4503599627370561. The latter factors as 3² · 37 · 71 · 190483425427. Consequently the next binary code contains a bit at position π(190483425427)−1. The cross-check program verifies these three steps and the factorization by trial division. This agrees with the obstacle recorded for [A288569](https://oeis.org/A288569). Such growth invalidates a direct descent argument and does not imply divergence.

## Exhaustive finite cycle search

**Computed separately from Lean.** No positive cycle fully contained in [1, 2^47−1] was found. This leaves open cycles with larger terms and all unbounded trajectories.

For a bound 2^b, suppose a positive x on a cycle has predecessor y in that box. Every prime factor of y must be among the first b primes, since any higher rank forces a(y) ≥ 2^b. The product of its distinct prime factors is at most y. Therefore enumerating the nonempty subsets of the first b primes whose product is below 2^b and considering their binary codes covers each possible x. Recursion adds primes in increasing order. Testing the product by integer division before multiplication prevents overflow. For each resulting code, remove all powers of the first b primes. If a factor remains, the next code leaves the box. Otherwise the next code is computed exactly. The cycle detector compares against a fixed starting point within successively doubled blocks. A trajectory staying in the box and avoiding zero must eventually repeat, so a block on its cycle longer than the period will detect it.

| b | Distinct positive candidate codes | Reached 0 within the box | Left the box | Longest prefix in the box |
|---|---:|---:|---:|---:|
| 40 | 24,994,069 | 16,727 | 24,977,342 | 11 |
| 47 | 348,726,873 | 35,883 | 348,690,990 | 11 |

The longest prefix counts steps up to and including the first transition to zero or outside the box. Leaving the box is inconclusive. An independent direct sieve of every starting value for b = 2 through 18 reproduces all four statistics without the product recursion.

```sh
g++ -std=c++17 -O3 -Wall -Wextra cycles.cpp -o cycles
./cycles 40
./cycles 47
python3 crosscheck.py ./cycles
```

## Provenance and verification

- The [linked PR #10186](https://github.com/google-deepmind/formal-conjectures/pull/10186) concerns prime powers. [Left to Solve](https://lefttosolve.com/p/OeisA87207.conjecture) describes a related reduction for short gaps between two prime ranks. The proofs here derive the block bound directly and make no priority claim.
- [OEIS A286611](https://oeis.org/A286611) discusses necessary conditions for two-cycles. The computation above searches for every possible period within the chosen box.
- R. P. Brent, [An improved Monte Carlo factorization algorithm](https://maths-people.anu.edu.au/~brent/pd/rpb051i.pdf), BIT 20 (1980), 176–184, section 2. The search uses deterministic doubling for cycle detection only. Prime factorization uses trial division.
- Searches for the sequence identifier and iteration did not locate a paper settling the full problem. The cited sources provide the question, related partial progress and the search method.
- The Lean module compiled with Lean 4.33.1 against the reference Mathlib installation. All nine public theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. The C++ tests carry no kernel certificate. The original universal target is a proposition definition and is still unproved.

## Corrected pointwise equivalence

The additional Lean module `PrimePower.lean` proves that for each n ≥ 2, the orbit reaches zero if and only if it visits a prime power, with exponent 1 allowed. A non-prime-power n ≥ 2 has at least two distinct prime factors, so its image is at least 2. Induction on a terminating orbit's length forces a prime-power visit. Conversely a prime power maps to a power of two and then reaches zero in at most two further steps. The universal equivalence handles 0 and 1 separately.

For every prime p ≥ 5 and e ≥ 2 the trajectory pᵉ → 2^(π(p)−1) → 1 → 0 never visits a prime. Its starting value is neither prime nor a power of two. The exponent in the second term is at least 2, so the entire family contradicts the auxiliary prime-visit assertion. This is `no_prime_visit`. See the [source comment](https://github.com/oeis/oeisdata/blob/main/seq/A087/A087207.seq).
