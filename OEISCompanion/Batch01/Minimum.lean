import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
In the real optimization problem (2.2)–(2.4) of Niu and Zhang,
https://doi.org/10.13140/RG.2.2.16430.11848, the exact minimum
is negative for every positive dimension l and every positive value P of π(D).
Here r denotes the paper's l₁. The proof uses a constant x vector.
It concerns the continuous relaxation only.
-/

namespace MurthyOptimization
open Finset

noncomputable def objective {l : ℕ} (y : Fin l → ℝ) : ℝ :=
  ∑ i, (y i ^ 2 + y i)

def feasible {l r : ℕ} (P : ℝ) (x y : Fin l → ℝ) (u : Fin r → ℝ) (z : ℝ) : Prop :=
  (∑ i, x i ^ 2) + (∑ i, y i ^ 2) + (∑ j, u j ^ 2) = P * z ∧
  (∑ i, (x i ^ 2 + x i)) + (∑ i, y i ^ 2) + (∑ j, (u j ^ 2 + u j)) =
    P + (l : ℝ) + (r : ℝ)

theorem lower_bound {l : ℕ} (y : Fin l → ℝ) : -(l : ℝ) / 4 ≤ objective y := by
  calc
    -(l : ℝ) / 4 = ∑ _i : Fin l, (-(1:ℝ) / 4) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ objective y := by
      apply sum_le_sum
      intro i _
      nlinarith [sq_nonneg (y i + 1 / 2)]

/-- The lower bound is attained on the constraint set, even with all u equal to zero. -/
theorem negative_minimum (l r : ℕ) (hl : 0 < l) (P : ℝ) (hP : 0 < P) :
    (∀ y : Fin l → ℝ, -(l : ℝ) / 4 ≤ objective y) ∧
    ∃ (x y : Fin l → ℝ) (u : Fin r → ℝ) (z : ℝ),
      feasible P x y u z ∧ objective y = -(l : ℝ) / 4 ∧ objective y < 0 := by
  have h : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  let s : ℝ := (P + r) / l + 1
  have hs : 0 ≤ s := add_nonneg (div_nonneg (by linarith) h.le) zero_le_one
  let t := Real.sqrt s - 1/2
  have ht : t ^ 2 + t = s - 1/4 := by
    dsimp [t]
    nlinarith [Real.sq_sqrt hs]
  have hdiv : (l : ℝ) * ((P + r) / l) = P + r := mul_div_cancel₀ _ h.ne'
  have hval : objective (fun _ : Fin l => -(1:ℝ)/2) = -(l : ℝ) / 4 := by
    rw [objective, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨lower_bound, fun _ => t, fun _ => -1/2, fun _ => 0,
    ((l : ℝ)*t^2 + l*( (-1:ℝ)/2 )^2) / P, ?_, hval, ?_⟩
  · constructor
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (0:ℝ)^2 = 0 by ring, mul_zero, add_zero]
      exact (mul_div_cancel₀ _ hP.ne').symm
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ht,
        show (0:ℝ)^2 = 0 by ring, mul_zero, add_zero]
      dsimp [s]
      linarith
  · rw [hval]
    linarith

end MurthyOptimization

#check MurthyOptimization.negative_minimum
#print axioms MurthyOptimization.lower_bound
#print axioms MurthyOptimization.negative_minimum
