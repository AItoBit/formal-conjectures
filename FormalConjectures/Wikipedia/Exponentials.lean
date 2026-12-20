/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Exponentials conjectures and theorems

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Four_exponentials_conjecture)
- [OAI26] OpenAI, [Schanuel’s conjecture](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026), 2026.
- [Sutherland, independent checks of the FourExponentials challenge](https://math.mit.edu/~drew/schanuel/)
-/

@[expose] public section

open Complex

namespace Exponentials

/--
**Four exponentials conjecture**
Let $x_0, x_1$ and $y_0, y_1$ be $\mathbb Q$-linearly independent pairs of complex numbers,
then some $e^{x_i y_j}$ is transcendental.

OpenAI [OAI26] reports a proof of the four exponentials conjecture.
-/
@[category research open, AMS 33]
theorem four_exponentials_conjecture (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j)) := by
  sorry

/--
The four exponential conjecture would imply that for any irrational number $t$,
at least one of the numbers $2^t$ and $3^t$ is transcendental.

OpenAI [OAI26] derives this consequence using the pairs $(\log 2, \log 3)$ and $(t, 1)$.
-/
@[category research open, AMS 11]
theorem two_pow_three_pow_transcendental (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  sorry

end Exponentials
