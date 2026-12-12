# OEIS proof companion for batch 01

This directory is a standalone Lean 4.33.1 project. It contains partial results for nine open statements at the [pinned revision](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS). None of the nine universal questions is claimed as solved. The statements are recorded as propositions, and the proofs below do not use them as axioms.

| Sequence | Checked result | Notes |
|---|---|---|
| A109908 and A109909 | The first index producing a prime can be prescribed. Every residue class admits examples with arbitrarily many initial failures. | [Murthy](Research/pair/notes.md) |
| A078729 | The polynomial is irreducible for lengths at least six and has no fixed prime divisor. | [Product plus one](Research/primes/notes.md) |
| A108129 | A progression of Riesel multipliers, including 509203. Minimality remains open. | [Cover](Research/primes/notes.md) |
| A087207 | Termination is equivalent to reaching a prime power for inputs at least two. Seven steps are optimal for factors in a four-prime window. | [Orbits](Research/map/notes.md) |
| A004290 | Exact value at each benchmark, full comparisons through exponent four, and a general length bound. | [Decimal multiples](Research/digits/notes.md) |
| A110835 | Reduction to a band of rows of order the square root of the width. | [Intervals](Research/intervals/notes.md) |
| A119563 | Composite terms avoiding all prime divisors up to any fixed bound along an infinite arithmetic progression. | [Exponential sequences](Research/exponents/notes.md) |
| A007013 | Pairwise coprimality, growth of the smallest prime divisor and constraints on the next unknown term. | [Catalan–Mersenne](Research/exponents/notes.md) |

[OEIS/Fidelity.lean](OEIS/Fidelity.lean) checks the local formulations. [OEIS/MurthyAudit.lean](OEIS/MurthyAudit.lean) and [Minimum.lean](Minimum.lean) address two steps in a proposed proof. The [statement review](Research/referee/audit.md) gives the details. Some notes include explicitly labelled informal arguments and independent finite computations.

## Reproduce the checks

From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Minimum.lean
```

The logs in Verification cover 115 declarations and two additional optimization lemmas. Their dependencies are restricted to the standard Lean foundations. To repeat the separate computations, run `bash replay.sh` with Python 3.11 or newer and a C++17 compiler.

The source definitions are adapted under the Apache 2.0 license. OpenAI Codex assisted with the proof development and verification.
