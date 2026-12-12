# OEIS batch 04 · verification in progress

The 71 declarations in `OEIS.lean` passed elaboration in Lean 4.33.1 and the [axiom audit](Verification/first-pass.log). The ten original statements are tracked separately as propositions. See [the statement comparison](Verification/questions.md) and [the numerical checks](Verification/computations.log).

The [sieve argument](Research/asymptotic/Proof.md) and `Greathouse.lean` await the complete dependency build. No verified solution of the asymptotic questions is claimed in this checkpoint.

The [upstream pull request](https://github.com/google-deepmind/formal-conjectures/pull/10270) connects A034693 with A034694. It preserves the two open statements.
