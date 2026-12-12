# OEIS batch 04 · Lean 4.33.1

The main result is the unboundedness of the least multiplier in A034693 divided by the product of the first two iterated logarithms. This proves Greathouse's counterconjecture and disproves the big-O conjecture of Ordowski for the definitions in the [upstream file](https://github.com/google-deepmind/formal-conjectures/blob/46e2dd1dea3172a525af7c063578e4a2ff2c0513/FormalConjectures/OEIS/34693.lean). No priority claim is made.

- [Proof and sources](Research/asymptotic/Proof.md)
- [Lean proof](Greathouse.lean) ending with `OeisA34693.a_unbounded` and `OeisA34693.not_a_isBigO`
- [Axiom report](Verification/Greathouse.log)
- [Original and translated statements](Verification/questions.md)
- [Notice and attribution](NOTICE)

The eight remaining statements have partial results. The independent [upstream PR](https://github.com/google-deepmind/formal-conjectures/pull/10270) proves the relation between A034693 and A034694 and the pointwise equivalence of two open bounds. It does not change any conjecture status.

Run `bash verify.sh` from this directory to rebuild all three modules and audit the dependencies. To check the saved logs only, run `python3 Verification/check.py`. Mathlib is pinned in the manifest. The Python experiments require NumPy and SymPy and can be run separately with `bash replay.sh`.

Prepared with OpenAI Codex. The supporting sieve formalization by OpenAI is used under Apache-2.0. The only change in that file is the narrowed Mathlib import list.
