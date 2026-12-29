/-
Copyright 2026 The Formal Conjectures Authors.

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
# Landau's extremal problem for cosine polynomials

We take the infimum over all finite degrees at once. At zero the value of a cosine
polynomial is the sum of its coefficients.

*References:*
- E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen* (1909),
  [§65, p. 251](https://openmaths.org/editions/landau-verteilung-der-primzahlen/).
- Sz. Gy. Révész, [Serdica Math. J. 33 (2007), pp. 126–129](
  https://www.renyi.hu/~revesz/ChakalovLandauSerdica.pdf#page=2), equations (1.3) and (1.5).
- F. Alderliefste (coord.), *Forgotten open questions*,
  [p. 32, question 15.1](https://hexagonmath.org/pdf/2612.07480v1#page=32).
-/

@[expose] public section

namespace LandauCosine

/-- Admissible cosine polynomials of degree at most $n$. Coefficients above $n$ are unused. -/
def Admissible (n : ℕ) (a : ℕ → ℝ) : Prop :=
  1 ≤ n ∧ 0 < a 0 ∧ a 0 < a 1 ∧ (∀ k, 2 ≤ k → k ≤ n → 0 ≤ a k) ∧
    ∀ x : ℝ, 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * Real.cos (k * x)

/-- Possible values of Landau's quotient $g(0)/(a_1 - a_0)$ in degree at most $n$. -/
def ratios (n : ℕ) : Set ℝ :=
  {r | ∃ a : ℕ → ℝ, Admissible n a ∧ r = (∑ k ∈ Finset.range (n + 1), a k) / (a 1 - a 0)}

/-- The polynomial $(3 + 4\cos x)^2$ gives the sharp value in degree two. -/
@[category test, AMS 42]
theorem degree_two : IsLeast (ratios 2) 7 := by
  constructor
  · refine ⟨fun k ↦ if k = 0 then 17 else if k = 1 then 24 else 8, ?_, ?_⟩
    · refine ⟨by decide, by norm_num, by norm_num, ?_, ?_⟩
      · intro k hk hk'
        have : k = 2 := by omega
        subst k
        norm_num
      · intro x
        norm_num [Finset.sum_range_succ, Real.cos_two_mul]
        nlinarith [sq_nonneg (3 + 4 * Real.cos x)]
    · norm_num [Finset.sum_range_succ]
  · rintro r ⟨a, ⟨_, _, h, _, hg⟩, rfl⟩
    rw [le_div_iff₀ (sub_pos.mpr h)]
    specialize hg (Real.arccos (-(3 / 4 : ℝ)))
    have hc : Real.cos (Real.arccos (-(3 / 4 : ℝ))) = -(3 / 4 : ℝ) :=
      Real.cos_arccos (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Real.cos_two_mul, hc] at hg ⊢
    linarith

/-- The infimum of Landau's quotients over all degrees. -/
noncomputable def landau.answer : ℝ := sorry

/-- Question 15.1. What is the exact infimum of $g(0)/(a_1-a_0)$ over admissible
cosine polynomials of arbitrary finite degree? -/
@[category research open, question value, AMS 11 42]
theorem landau : IsGLB (⋃ n, ratios n) landau.answer := by
  sorry

end LandauCosine
