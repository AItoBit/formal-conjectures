/-
Sequence definition and target adapted from FormalConjectures/OEIS/7013.lean
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
The proofs below are partial results on the Catalan–Mersenne sequence.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasLehmer

namespace OeisA7013

def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | n + 1 => 2 ^ a n - 1

def target : Prop := ∀ n : ℕ, (a n).Prime

private theorem step (n : ℕ) : a (n + 1) = 2 ^ a n - 1 := rfl

private theorem lower (n : ℕ) : 2 ≤ a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [step]
    have h : 4 ≤ 2 ^ a n := Nat.pow_le_pow_right (n := 2) (by decide) ih
    omega

private theorem no_two (n : ℕ) : ¬ 2 ∣ a (n + 1) := by
  have h : 2 ∣ 2 ^ a n := Nat.pow_dvd_pow 2 (m := 1) (by have := lower n; omega)
  have hpos : 0 < (2 : ℕ) ^ a n := Nat.pow_pos (by decide)
  rw [step]
  omega

/-- The terms are pairwise coprime, regardless of the primality question. -/
theorem coprime_terms {i j : ℕ} (hij : i < j) : (a i).Coprime (a j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact Nat.prime_two.coprime_iff_not_dvd.mpr (no_two j)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h := (ih (j := j) (by omega)).gcd_eq_one
      rw [Nat.coprime_iff_gcd_eq_one, step, step j, Nat.pow_sub_one_gcd_pow_sub_one, h]
      decide

/-- A factor p of the next term yields a nontrivial divisor g of this term
with 2g dividing p−1. No primality assumption on this term is needed. -/
theorem factor_constraint {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ a (n + 1)) :
    ∃ g : ℕ, 2 ≤ g ∧ g ∣ a n ∧ 2 * g ∣ p - 1 := by
  have hp2 : p ≠ 2 := fun h => no_two n (h ▸ hd)
  have hpodd := hp.odd_of_ne_two hp2
  have hfermat : 2 ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hpodd)
  have hd' : p ∣ 2 ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.pow_pos (by decide))).mp hfermat.symm
  let g := (a n).gcd (p - 1)
  have hpow : p ∣ 2 ^ g - 1 := by
    unfold g
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    rw [step] at hd
    exact Nat.dvd_gcd hd hd'
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := lower n; omega)
  have hg1 : g ≠ 1 := by
    intro he
    rw [he] at hpow
    exact hp.not_dvd_one hpow
  have hga : g ∣ a n := Nat.gcd_dvd_left _ _
  have hcop : Nat.Coprime 2 g := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro htwo
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact no_two m (htwo.trans hga)
  have heven : 2 ∣ p - 1 := by
    have := Nat.odd_iff.mp hpodd
    omega
  exact ⟨g, by omega, hga, hcop.mul_dvd_of_dvd_of_dvd heven (Nat.gcd_dvd_right _ _)⟩

/-- In particular, even on a hypothetical composite tail the least prime
factor more than doubles at every step after the first. -/
theorem minFac_growth {n : ℕ} (hn : 0 < n) :
    2 * (a n).minFac + 1 ≤ (a (n + 1)).minFac := by
  have hne : a (n + 1) ≠ 1 := by have := lower (n+1); omega
  have hp := Nat.minFac_prime hne
  obtain ⟨g, hg, hga, hgp⟩ := factor_constraint hn hp (Nat.minFac_dvd _)
  have hm := Nat.minFac_le_of_dvd hg hga
  have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hgp
  omega

theorem exponential_lower (n : ℕ) : 2 ^ (n + 2) ≤ (a (n + 1)).minFac + 1 := by
  induction n with
  | zero => rw [show a (0+1) = 3 by rfl, Nat.prime_three.minFac_eq]; decide
  | succ n ih =>
    have h := minFac_growth (n := n + 1) (by omega)
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
    omega

/-- At the first failure of primality (if any), every prime divisor of the
composite term is congruent to 1 modulo twice the preceding term. -/
theorem prime_predecessor {n p : ℕ} (hn : 0 < n) (ha : (a n).Prime)
    (hp : p.Prime) (hd : p ∣ a (n + 1)) : 2 * a n ∣ p - 1 := by
  obtain ⟨g, hg, hga, hgp⟩ := factor_constraint hn hp hd
  have he := (ha.eq_one_or_self_of_dvd g hga).resolve_left (by omega)
  rwa [← he]

theorem c4_prime : (a 4).Prime := by
  change (mersenne 127).Prime
  exact lucas_lehmer_sufficiency 127 (by decide) (by norm_num)

theorem c5_divisor {p : ℕ} (hp : p.Prime) (hd : p ∣ a 5) :
    340282366920938463463374607431768211454 ∣ p - 1 :=
  prime_predecessor (by decide) c4_prime hp hd

#print axioms c4_prime
#print axioms c5_divisor
#print axioms coprime_terms
#print axioms factor_constraint
#print axioms minFac_growth
#print axioms exponential_lower
#print axioms prime_predecessor

end OeisA7013
