# A004290 · Strict records among decimal 0–1 multiples

## Scope

For every natural number k and every natural number n below 10ᵏ − 1, the question asks whether a(n) < a(10ᵏ − 1). The function a takes the infimum in the natural numbers of all **positive** multiples whose decimal digits belong to {0,1}. Thus a(0) = 0 and the k = 0 comparison is vacuous. The Lean definition and quantifiers follow [Formal Conjectures, revision 9c07ad1](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/4290.lean#L129). No global proof or counterexample was obtained.

## Exact benchmark and finite comparisons

Write R(d) = (10ᵈ − 1)/9. For positive k put B = 10ᵏ. A decimal 0–1 number m below B⁹ decomposes into nine k-digit blocks, padding with leading zeros. Each block lies between 0 and R(k). Because B ≡ 1 modulo B − 1, their sum is congruent to m. If m is a positive multiple of B − 1 then this sum is a positive multiple of B − 1, at most 9R(k) = B − 1. Each block therefore attains its maximum. This forces m = R(9k). Conversely, all nine blocks equal to R(k) give a multiple of B − 1. This proves the benchmark for positive k, and the zero convention gives it for k = 0.

The Lean theorem `benchmark` uses that block argument. The theorem `strict_record_through_4` covers every required n for k from 0 through 4. It checks 9,998 positive-index witnesses, reusing smaller ranges under the increasing thresholds. For each entry x the checker verifies 0 < x < R(9k), divisibility by the corresponding n and all decimal digits. A witness need not be minimal because a(n) ≤ x. Lean checks all these tests by kernel reduction. The witness generator is outside the trusted proof.

## Independent finite calculation

Run `python3 certificates.py 5` to regenerate exact integer witnesses through n = 99,998. The calculation removes factors common with 10 by successive gcds, one trailing zero per step. For the remaining modulus m the bit at residue r records whether a sum of a subset of the powers of ten processed so far is congruent to r. A cyclic shift and bitwise union incorporate the next power. Upon finding a nonempty zero sum, backtracking recovers the integer. The script checks the digits, positivity, divisibility and upper bound directly. These checks are additional numerical evidence for k = 5.

| k | Last index checked | Largest witness | Index attaining it |
|---|---:|---:|---:|
| 1 | 8 | 1110 | 6 |
| 2 | 98 | 111111111000 | 72 |
| 3 | 998 | 111111111111111111000 | 792 |
| 4 | 9,998 | 111111111111111111111111111000 | 7,992 |
| 5 | 99,998 | 1000001010001010101110101110111110111111111 | 76,923 |

## A uniform upper bound via additive combinatorics

Let 0 < n ≤ 10ᵏ, and choose a natural t with 4k < 2ᵗ. We obtain

**a(n) < 10^(12kt + 4k + 1).**

For the smallest such t this gives O(k log(k + 2)) decimal digits. The conjecture needs a bound on the scale of 9k with a strict comparison to R(9k).

First suppose that n is coprime to 10. In the group of residues modulo n let S(c,j) consist of residues of c times decimal 0–1 strings of length j, allowing leading zeros. Concatenation gives

S(c,j+k) = S(c,j) + S(c·10ʲ,k).

If c is a unit, the ninefold sumset of S(c,k) covers the entire group. Indeed any residue after scaling by the inverse of c has a representative below 10ᵏ. Split each decimal digit d into d ones and 9−d zeros across nine strings. This uses nine independent copies of the same set.

Set A = S(c,j) and B = S(c·10ʲ,k). The Plünnecke–Ruzsa inequality gives

n = |9B| ≤ (|A+B|/|A|)⁹ |A|.

Consequently n |S(c,j)|⁸ ≤ |S(c,j+k)|⁹. Iterating from |S(c,0)| = 1 yields

n^(9ʳ) ≤ |S(c,kr)|^(9ʳ) n^(8ʳ).

Take r = 6t. Since 2·8⁶ < 9⁶ and n ≤ 2^(4k), we have 4k·8ʳ < 9ʳ and n^(8ʳ) < 2^(9ʳ). Hence |S(c,kr)| > n/2. Two such sets for c = 10 and c = 10^(kr+1) must sum to every residue, by intersecting one with the appropriate translate of the negative of the other. Represent −1 and append a final digit 1. This constructs a positive multiple of n of at most 2kr + 1 digits.

For arbitrary n repeatedly divide by gcd(n,10) while it exceeds one. Each step at least halves the input, so at most 4k steps suffice. Reverse each step by multiplying the constructed witness by ten. The result has at most 12kt + 4k + 1 digits.

The Lean theorem `logarithmic_blocks` proves this inequality uniformly. For natural j, t, k satisfying 4j < 2ᵗ and 12jt + 4j + 1 < 9k, the corollary `strict_record_prefix` proves the original strict comparison throughout 0 ≤ n ≤ 10ʲ. Indeed 10^(12jt + 4j + 1) ≤ R(9k). Both modules were checked with Lean 4.33.1 and the principal results report only `propext`, `Classical.choice` and `Quot.sound`.

The exact gap is substantial. Nine copies of one block set cover the residue group, but the nine blocks in the original problem carry distinct scale factors 10^(ik) modulo n. Coverage by nine identical copies does not justify coverage by these nine dilates. A proof only needs a zero sum from those nine scaled sets with at least one nonzero digit and at least one zero digit. The argument above achieves a nonempty zero sum after a larger number of blocks.

## Sources and comparison

- [OEIS A004290](https://oeis.org/A004290) records David Radcliffe's question and the at-most-n-digits bound attributed to Chai Wah Wu. [OEIS A268610](https://oeis.org/A268610) lists record indices through 999,999, which already gives numerical context beyond the finite Lean result.
- [Fung Cheok Yin's OEIS Wiki note](https://oeis.org/wiki/User%3AFUNG_Cheok_Yin/proof%28i%29_A004290) concerns the exact benchmark. The proof above uses bounded block sums.
- [PR 10184](https://github.com/google-deepmind/formal-conjectures/pull/10184) concerns a bound of 10ⁿ. [Dickson Wu's Palomar entry, 29 November 2026](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000014) reports strict comparisons for k ≤ 2 and additional families. This is a description of the indexed results. Their verification was not rerun here.
- [Giorgis Petridis, New Proofs of Plünnecke-type Estimates for Product Sets in Groups](https://arxiv.org/pdf/1101.3507), Theorem 1.2 with nine summands and no subtrahends, and [Plünnecke's Inequality](https://arxiv.org/abs/1101.2532) give background on the sumset method. The exact inequality used is Mathlib's `Finset.pluennecke_ruzsa_inequality_nsmul_add`, independently of the bibliographic summaries.

These results carry no claim of priority or of an exhaustive literature review.
