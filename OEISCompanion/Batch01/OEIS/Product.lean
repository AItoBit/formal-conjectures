/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0

The sequence definition and the statement below are adapted from
google-deepmind/formal-conjectures, FormalConjectures/OEIS/78729.lean,
revision 9c07ad104a66d835e6318480010d5c17f940adec.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OeisA78729

open Classical in
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k, 0 < k ∧ (∏ i ∈ Finset.range n, (k + i + 1) + 1).Prime then
    Nat.find h
  else
    0

def target : Prop := ∀ n : ℕ, 0 < n → (a n = 0 ↔ n = 4)

/-- Positive shifts k are required in the original question. -/
def value (n k : ℕ) : ℕ := (∏ i ∈ Finset.range n, (k + i + 1)) + 1

theorem nonzero_iff (n : ℕ) :
    a n ≠ 0 ↔ ∃ k : ℕ, 0 < k ∧ (value n k).Prime := by
  classical
  unfold value
  rw [a]
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => (Nat.find_spec h).1.ne'⟩
  · rename_i h
    exact ⟨fun hh => (hh rfl).elim, fun hh => (h hh).elim⟩

theorem four : a 4 = 0 := by
  by_contra hf
  obtain ⟨k, _, hp⟩ := (nonzero_iff 4).mp hf
  have he : value 4 k = (k^2 + 5*k + 5) * (k^2 + 5*k + 5) := by
    simp only [value, Finset.prod_range_succ, Finset.prod_range_zero]
    ring
  rw [he] at hp
  have h := Nat.mul_le_mul_left (k^2 + 5*k + 5) (show 2 ≤ k^2 + 5*k + 5 by omega)
  exact Nat.not_prime_of_dvd_of_ne (dvd_mul_right _ _) (by omega) (by omega) hp

private theorem initial_nonzero (n : ℕ) (hn : 0 < n) (h : n ≤ 5) (hne : n ≠ 4) :
    a n ≠ 0 := by
  apply (nonzero_iff n).mpr
  interval_cases n
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · contradiction
  · exact ⟨2, by decide, by decide +kernel⟩

theorem remaining_iff :
    target ↔ ∀ n : ℕ, 6 ≤ n → ∃ k : ℕ, 0 < k ∧ (value n k).Prime := by
  constructor
  · intro h n hn
    apply (nonzero_iff n).mp
    intro he
    have := (h n (by omega)).mp he
    omega
  · intro h n hn
    constructor
    · intro he
      by_contra hf
      by_cases hl : 6 ≤ n
      · exact (nonzero_iff n).mpr (h n hl) he
      · exact initial_nonzero n hn (by omega) hf he
    · rintro rfl
      exact four

/-- The values can simultaneously avoid every divisor in [2,B] at arbitrarily
large shifts. The same holds even in the exceptional square case. -/
theorem avoid_small_divisors (n : ℕ) (hn : 0 < n) (B T : ℕ) :
    ∃ k : ℕ, T < k ∧ ∀ p : ℕ, 2 ≤ p → p ≤ B → ¬ p ∣ value n k := by
  let j := B + T + 2
  have hj : B + T + 2 ≤ j.factorial := Nat.self_le_factorial j
  refine ⟨j.factorial - 1, by omega, ?_⟩
  intro p hp hpB hdiv
  have hd : p ∣ j.factorial := Nat.dvd_factorial (by omega) (by unfold j; omega)
  have hprod : p ∣ ∏ i ∈ Finset.range n, (j.factorial - 1 + i + 1) := by
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun i => j.factorial - 1 + i + 1)
      (Finset.mem_range.mpr hn))
    change p ∣ j.factorial - 1 + 0 + 1
    rwa [show j.factorial - 1 + 0 + 1 = j.factorial by omega]
  have h1 := Nat.dvd_one.mp ((Nat.dvd_add_right hprod).mp hdiv)
  omega

open Polynomial

noncomputable def poly (n : ℕ) : ℤ[X] :=
  (∏ i ∈ Finset.range n, (X + C ((i : ℤ) + 1))) + 1

theorem eval_poly (n k : ℕ) : (poly n).eval (k : ℤ) = (value n k : ℤ) := by
  simp [poly, value, eval_prod, add_assoc]

private def pt (i : ℕ) : ℤ := -((i : ℤ)+1)

private theorem eval_pt {n i : ℕ} (hi : i < n) : (poly n).eval (pt i) = 1 := by
  rw [poly, eval_add, eval_one, eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [pt])]
  exact zero_add _

theorem degree_poly (n : ℕ) (hn : 0 < n) : (poly n).natDegree = n := by
  have hd : (∏ i ∈ Finset.range n, (X + C ((i : ℤ) + 1))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C]
    simp
  rw [poly, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, hd]; exact hn)]
  exact hd

private theorem far {x y : ℤ} (g : ℤ[X]) (hx : IsUnit (g.eval x))
    (hy : IsUnit (g.eval y)) (hxy : 3 ≤ (x-y).natAbs) : g.eval x = g.eval y := by
  by_contra h
  have hle := Int.natAbs_le_of_dvd_ne_zero (sub_dvd_eval_sub x y g) (sub_ne_zero.mpr h)
  rcases Int.isUnit_iff.mp hx with hx | hx <;>
    rcases Int.isUnit_iff.mp hy with hy | hy <;> omega

/-- Each proper factor would be ±1 at all n points. The gaps force all signs
to agree when n ≥ 6. Interpolation then forces a constant unit. -/
private theorem factor_unit {n : ℕ} (hn : 6 ≤ n) (g : ℤ[X])
    (hg : g ∣ poly n) (hdeg : g.natDegree < n) : IsUnit g := by
  have hu : ∀ i : ℕ, i < n → IsUnit (g.eval (pt i)) := by
    intro i hi
    obtain ⟨q, hq⟩ := hg
    have h := eval_pt hi
    rw [hq, eval_mul] at h
    exact isUnit_of_dvd_one ⟨q.eval (pt i), h.symm⟩
  have h0 := hu 0 (by omega)
  have h5 := hu 5 (by omega)
  have hs : ∀ i : ℕ, i < n → g.eval (pt i) = g.eval (pt 0) := by
    intro i hi
    by_cases h : 3 ≤ i
    · exact far g (hu i hi) h0 (by unfold pt; omega)
    · exact (far g (hu i hi) h5 (by unfold pt; omega)).trans
        (far g h5 h0 (by unfold pt; omega))
  have he : g = C (g.eval (pt 0)) := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin n => pt i.val)
    · intro i j hij
      apply Fin.ext
      simpa [pt] using hij
    · intro i
      rw [eval_C]
      exact hs i.val i.isLt
    · simp [hdeg]
  exact Polynomial.isUnit_iff.mpr ⟨_, h0, he.symm⟩

/-- The irreducibility side of the prime-value problem for every remaining n. -/
theorem irreducible_poly (n : ℕ) (hn : 6 ≤ n) : Irreducible (poly n) := by
  have hdeg := degree_poly n (by omega)
  have hp : poly n ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  refine ⟨not_isUnit_of_natDegree_pos _ (by omega), ?_⟩
  intro g h he
  have hg : g ≠ 0 := by intro hz; simp [hz] at he; contradiction
  have hh : h ≠ 0 := by intro hz; simp [hz] at he; contradiction
  have hsum := natDegree_mul hg hh
  rw [← he, hdeg] at hsum
  by_cases hlt : g.natDegree < n
  · exact Or.inl (factor_unit hn g ⟨h, he⟩ hlt)
  · exact Or.inr (factor_unit hn h ⟨g, he.trans (mul_comm g h)⟩ (by omega))

#print axioms nonzero_iff
#print axioms four
#print axioms remaining_iff
#print axioms avoid_small_divisors
#print axioms eval_poly
#print axioms degree_poly
#print axioms irreducible_poly

end OeisA78729
