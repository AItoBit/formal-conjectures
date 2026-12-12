# Proof companion for [Formal Conjectures PR #10262](https://github.com/google-deepmind/formal-conjectures/pull/10262)

This branch adds reproducible checks and supplementary partial results to [the ten OEIS modules under review](https://github.com/google-deepmind/formal-conjectures/pull/10262/files). The parent commit is b92170eef78dd9402c46179c5f6efa40a4361518. The eleven original conjectures remain unresolved.

- [OEISProofs.lean](OEISProofs.lean) checks the partial results independently of the ten OEIS imports. The original questions appear as propositions. No proof assumes any of them. The file also proves that a solution to Hasler’s condition with k > 1 cannot have k − 1 a prime power, and that a counterexample to the order conjecture would give a Wieferich prime distinct from 1093 and 3511.
- [HaslerSieve.lean](HaslerSieve.lean) excludes every k = 4pᵐ with p an odd prime and m positive. The weaker condition that k − 1 divides 2ᵏ − 1 forces k = 36 in this family. Direct evaluation then excludes 36 from the full problem.
- [Audit.lean](verification/Audit.lean) imports the ten modules in the PR. It prints the types and axiom dependencies of 31 new theorems and three rewritten tests. The final eleven queries identify the original declarations that still depend on placeholders.

## Reproduce

With Git, elan and Python 3 installed, run the following commands.

```bash
git clone --branch oeis-10262-proof-companion --single-branch https://github.com/AItoBit/formal-conjectures.git
cd formal-conjectures
lake exe cache get
bash OEISCompanion/verification/run.sh
```

The script builds the ten modules with warnings treated as errors. It checks source hashes and the axiom reports for all three Lean files. The allowed axioms for proved results are `propext`, `Classical.choice` and `Quot.sound`. The two supplementary files are checked separately to avoid duplicate declarations.

The definitions and examples are adapted from the Formal Conjectures project under [Apache 2.0](../LICENSE). OpenAI Codex assisted with the proof development and verification.
