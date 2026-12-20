import FormalConjectures.Wikipedia.ErdosUlamProblem
import FormalConjectures.ErdosProblems.«212»
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-! Conditional reductions for Desai's Theorem 1.2, specialized to the rational plane.
Neither catalog question is used as a proof. The algebraic containment input is explicit. -/

namespace DistanceAudit
open ErdosUlamProblem
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem formulations :
    (∃ u : Set ℂ, Dense u ∧ u.Pairwise fun a b => dist a b ∈ Set.range Rat.cast) ↔
    ∃ S : Set Plane, Dense S ∧ PairwiseRationalDistances S := by
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  constructor
  · rintro ⟨u, hd, hr⟩
    refine ⟨e '' u, e.surjective.denseRange.dense_image e.continuous hd, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [e.isometry.dist_eq]
    by_cases h : a = b
    · exact ⟨0, by simp [h]⟩
    obtain ⟨r, hcast⟩ := hr ha hb h
    exact ⟨r, hcast.symm⟩
  · rintro ⟨s, hd, hr⟩
    refine ⟨e.symm '' s, e.symm.surjective.denseRange.dense_image e.symm.continuous hd, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    obtain ⟨r, hcast⟩ := hr a ha b hb
    exact ⟨r, hcast.symm.trans (e.symm.isometry.dist_eq a b).symm⟩

theorem negative_of_containment
    (h : ∀ s : Set Plane, PairwiseRationalDistances s →
      ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧
        ∀ x ∈ s, MvPolynomial.eval (fun i => x i) p = 0) :
    ¬ ∃ S : Set Plane, Dense S ∧ PairwiseRationalDistances S := by
  rintro ⟨s, hd, hr⟩
  obtain ⟨p, hp, hzero⟩ := h s hr
  let e : Plane ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  have hd' : Dense (e '' s) := e.surjective.denseRange.dense_image e.continuous hd
  have hs : e '' s ⊆ {x | MvPolynomial.eval x p = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hzero x hx
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact closure_minimal hs (isClosed_eq p.continuous_eval continuous_const) (hd' x)

theorem complex_negative_of_containment
    (h : ∀ s : Set Plane, PairwiseRationalDistances s →
      ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧
        ∀ x ∈ s, MvPolynomial.eval (fun i => x i) p = 0) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun a b => dist a b ∈ Set.range Rat.cast :=
  fun hu => negative_of_containment h (formulations.mp hu)

#print axioms complex_negative_of_containment
#print axioms formulations
#print axioms negative_of_containment
end DistanceAudit
