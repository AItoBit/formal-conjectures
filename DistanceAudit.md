# Erdős–Ulam in the two catalog formulations

20 December 2026 · Local ID 406 · Erdős problem 212

**Answer from external results.** No dense subset of the Euclidean plane has all pairwise distances rational. Desai's [Corollary 1.3](https://arxiv.org/abs/2612.20755) gives this answer. The contribution here is a checked equivalence of the two encodings and a checked last step, conditional on algebraic containment.

## What was checked

[Lean file](https://github.com/AItoBit/formal-conjectures/blob/11df40c4ffa27dd3af15f827b51109ba2a4de544/DistanceAudit.lean) · [Successful verification](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50603878117) · [Upstream declaration](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ErdosUlamProblem.lean)

The real-plane statement tests pairs including the diagonal. The complex-plane formulation quantifies over distinct pairs and uses membership in the range of the rational cast. The real orthonormal basis (1,i) identifies the two planes isometrically. The image of a dense set under either direction is dense, and the diagonal supplies the rational distance zero. The proof of `formulations` uses neither catalog theorem.

Specialize Desai's Theorem 1.2 to dimension two and the field of rationals. It supplies, for every set with the required distances, a nonzero real polynomial vanishing on the set. The coordinate homeomorphism sends a dense set to a dense subset of the ordinary function space. Polynomial evaluation is continuous, so the zero set is closed. If it contains a dense subset then the polynomial vanishes at every input. Polynomial function extensionality over the infinite field of real numbers forces the polynomial itself to be zero. This is the contradiction formalized in `negative_of_containment`. The complex version follows via `complex_negative_of_containment`.

The three declarations each reported only `propext`, `Classical.choice`, and `Quot.sound`. Both upstream modules built with warnings treated as errors. The allowed placeholders in those modules are not used in these proofs. The containment hypothesis is explicit. Desai uses the [strong Bombieri–Lang result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md). Neither that project nor the algebraic geometry in his paper was rebuilt here.

## Separate corroboration

In Andrew Sutherland's edition of the Alpöge–Anonymous–Claude proofs, [project 03](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/03-effective-mordell-skolem-ridout/src/P/DiophantineApplications/CurveAndDistanceBounds/UniformBounds.lean) proves a stronger structural conclusion. A rational-distance set with more than the fixed threshold has all but at most four points on one line or all but at most three on one circle. A dense set is infinite and cannot be contained in a line or circle together with finitely many points, since that union is closed and has empty interior.

The [project bridge](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/further/bridges/RationalDistanceSetsLineOrCircleProved.lean) targets the [standalone statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/further/statements/RationalDistanceSetsLineOrCircle.lean). The separate [Formal Conjectures bridge](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/further/formal-conjectures/ErdosUlamBridge.lean) takes that statement as a hypothesis and proves the negation in the real plane. I checked the copied predicate and existential statement against the upstream file, and checked the following SHA-256 values against the bridge header and [manifest](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/further/formal-conjectures/bridges.sha256).

| File | SHA-256 |
|---|---|
| RationalDistanceSetsLineOrCircle.lean | `417a9f72f93c9e81062b486ce7dba73bd64503e4d4120c7ab389f01b798a97a0` |
| ErdosUlamBridge.lean | `ccb426ae2ed489691a59bb6ab99c260a8345d43b2e4fbafbc27558b06b4e9899` |
| ErdosUlamBridge.log | `2e4cf5cc9397d5803dd962e291308e17c6c154e6276d8c711ae931992d726ae3` |

The [verification report](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/VERIFICATION.md#the-further-theorems) is external evidence. These comparisons are not an independent rebuild of project 03. A full local certificate would require importing and replaying the structural theorem and both bridges end to end.

The proposed reference change concerns only the Wikipedia entry. [PR #10393](https://github.com/google-deepmind/formal-conjectures/pull/10393) already covers the complex-plane file. Neither the proof-check workflow nor this report belongs in the upstream diff.
