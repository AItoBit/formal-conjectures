# Product primes and Riesel multipliers

Review date 2026-12-12. Both full targets remain unresolved in this work. The two files are stand-alone Lean 4.33.1 modules. The principal results use only standard Lean foundations. The companion Python check uses integer arithmetic and does not enter the Lean proofs.

## A078729

[OEIS A078729](https://oeis.org/A078729) asks whether the fourth term is the only zero. The [reference declaration](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/78729.lean#L101) and the retrieved main file agreed. [PR 10185](https://github.com/google-deepmind/formal-conjectures/pull/10185) addresses the square identity. The all-state GitHub search by OEIS identifier found that PR. The OEIS entry credits the zero question to Benoit Cloitre and lists a table to 1000 by Robert Israel including earlier terms by Sean A. Irvine. No assertion about that table is needed below.

For a positive length n set

$$F_n(X)=1+\prod_{i=1}^n(X+i).$$

The sequence returns the least **positive** k for which this value is prime, defaulting to zero. The 0-based Lean product adds one to each index before shifting. The final addition is outside the product. The statement excludes n = 0.

### Checked in Product.lean

1. `nonzero_iff` expands the default value and uses positivity of the least witness. For lengths 1, 2, 3, 5, shifts 1, 1, 2, 2 give respectively 3, 7, 61, 2521. For length 4 every output is the square of k² + 5k + 5, a number strictly larger than one. Thus `remaining_iff` reduces the exact target to finding a prime value for each n ≥ 6.
2. `avoid_small_divisors` works at every positive length. Choose k = (B + T + 2)! − 1. Then k > T and each integer between 2 and B divides k + 1, hence fails to divide the product plus one. This also works at length 4, so it cannot suffice for primality.
3. `eval_poly` identifies the integer polynomial with the natural-number output. `degree_poly` proves degree n. In `irreducible_poly` take n ≥ 6 and a factor g of degree less than n. At the n points −1, …, −n the product plus one is 1, so g takes values ±1. The difference x − y divides g(x) − g(y), hence points at distance at least 3 have equal signs. The points −1 and −6 agree. Every evaluation point is at distance at least 3 from one of those two points. All evaluations therefore agree, and interpolation forces g to be a constant unit. In any factorization at least one factor has degree less than n, establishing irreducibility in ℤ[X].

The classical classification of products of distinct integral linear factors plus one is described by Győry, Hajdu and Tijdeman in [Irreducibility criteria of Schur-type and Pólya-type, §1](https://doi.org/10.1007/s00605-010-0241-9). The proof above directly handles the relevant consecutive roots. These polynomials are monic by construction. The proved facts supply the irreducibility and local conditions for [Bunyakovsky's conjecture](https://www1.cmc.edu/pages/faculty/lenny/papers/bateman-horn.pdf#page=11), which would yield infinitely many prime values for each remaining length. We do not assume this conjecture. The missing step is one prime value per remaining length, with a shift allowed to depend on the length.

### Separate finite computation

`check_primes.py` constructs a Lucas certificate for every length from 1 to 100 other than 4. The output gives triples (n,k,g). Write V = F_n(k) and f = V − 1. The code completely factors f by trial prime division, checking the remainder is 1. It checks that g raised to f is 1 modulo V and that g raised to f/q is different from 1 modulo V for every prime q dividing f. The order of g is therefore f, forcing the units modulo V to contain at least V − 1 distinct residues. This forces V to be prime. The selected shifts need not be minimal. The 99 certificates are finite arithmetic results, separate from the universal Lean argument. No part of the search treats a failed certificate as a compositeness proof.

## A108129

[OEIS A108129](https://oeis.org/A108129) and the [reference declaration](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/108129.lean#L73) specify the least positive exponent m such that (2n − 1)·2^m − 1 is prime, with sentinel −1 at positive indices admitting no exponent. The special value a(0) = 0 is outside the target. The retrieved main file agreed. [PR 10187](https://github.com/google-deepmind/formal-conjectures/pull/10187) addresses the first conjunct. The all-state GitHub search by OEIS identifier found that PR.

### Checked in Riesel.lean

Let M = 5,592,405 = 3·5·7·13·17·241. Then 2^24 is congruent to 1 modulo M. Checking the 24 residues r shows that gcd(509203·2^r − 1,M) lies between 2 and 241. The gcd at each residue therefore supplies a proper divisor for every exponent in this class and every multiplier 509203 + 2Mt, t ≥ 0. This proves the stronger sequence identity

$$a(254602+5592405t)=-1$$

including the first conjunct at t = 0. For historical context see Finch-Smith and Groth, [J. Integer Sequences 28 (2025), §2.2](https://cs.uwaterloo.ca/journals/JIS/VOL28/Finch/finchs1.pdf#page=5) on the classical cover. The exact missing obligation in `exact_remaining_obligation` is a positive exponent giving a prime for each of the 254601 smaller positive indices.

### An obstruction to a covering argument

The 41 odd multipliers k in `candidates` match [PrimeGrid's dated list of 4 August 2024](https://www.primegrid.com/forum_thread.php?id=1731). A [secondary report](https://shoal.club/shoal/riesel-problem) gives the same count for 20 October 2026. We use the fixed list without making any assertion about its completeness today. We have not imported or verified prime certificates for other multipliers.

For each of the 41 multipliers the Lean file gives an explicit m > 0 such that

$$\gcd(k2^m-1,2^d-1)=1 \quad(1\le d\le 16384).$$

The search used a sufficient filter with the exponent L = lcm(1,…,20000), checking gcd(k·2^m − 1, 2^L − 1) by modular exponentiation as m increased. The proof in Lean checks the stated bound directly. It multiplies the 41 witnessed numbers and uses a balanced product tree for the 16384 numbers 2^d − 1. A kernel computation verifies that the two products are coprime. The divisibility of every corresponding factor into its product then proves the 41 individual assertions. The accompanying Python check independently computes a gcd for each d.

Consequently, any attempted cover of all exponents for a listed k by prime divisors must include a prime p for which 2 has multiplicative order greater than 16384 modulo p. This rules out every cover restricted to smaller orders, even when the chosen divisor depends on m. A composite witness may have only large-order prime divisors. The obstruction does not prove any of those witnesses prime or establish minimality. Next steps include certifying prime witnesses for cleared multipliers and restricting searches for covers to ones allowing a large-order divisor.

## Reproduction

Run `python3 check_primes.py` without optimization so Python assertions are active. The script locates the Riesel module in the same directory or in an OEIS directory in its ancestor tree. The file `checks.txt` records one run. For Lean use the package build with Lean and Mathlib 4.33.1. The checked arithmetic in the Lean modules uses kernel reduction.
