/-
The definition of a is taken from FormalConjectures/OEIS/87207.lean,
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0
https://www.apache.org/licenses/LICENSE-2.0
Reference revision 9c07ad104a66d835e6318480010d5c17f940adec.
The partial results and proofs below are independent of upstream proofs.
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.IntervalCases

namespace OeisA87207

def a (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.factorization n).support, 2 ^ (Nat.primeCounting p - 1)

def target : Prop := ∀ n : ℕ, ∃ k : ℕ, (a^[k]) n = 0

/-- Multiplicity of the prime 2 is irrelevant once it is positive. -/
theorem collapse_two (e c : ℕ) : a (2 ^ (e + 1) * c) = a (2 * c) := by
  by_cases hc : c = 0
  · simp [hc]
  simp only [a, Nat.support_factorization, Nat.primeFactors_mul
    (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hc,
    Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hc, Nat.primeFactors_pow_succ]

set_option maxHeartbeats 1600000 in
private theorem small (c : ℕ) (hc : c ≤ 18) : (a^[6]) c = 0 ∧ (a^[6]) (2 * c) = 0 := by
  interval_cases c <;> decide +kernel

/-- A uniform certificate for all binary shifts of a small mask. -/
theorem mask_terminates (e c : ℕ) (hc : c ≤ 18) : (a^[6]) (2 ^ e * c) = 0 := by
  cases e with
  | zero => simpa using (small c hc).1
  | succ e =>
    have h := (small c hc).2
    rw [show 6 = Nat.succ 5 from rfl, Function.iterate_succ_apply] at h ⊢
    rw [collapse_two]
    exact h

/-- An arbitrary block of successive prime ranks. Missing ranks are allowed. -/
def RankWindow (n m w : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, m + 1 ≤ Nat.primeCounting p ∧ Nat.primeCounting p ≤ m + w

/-- Pull out the common binary shift and bound the remaining mask. -/
theorem window_mask {n m w : ℕ} (h : RankWindow n m w) :
    ∃ c < 2 ^ w, a n = 2 ^ m * c := by
  let r (p : ℕ) := Nat.primeCounting p - 1 - m
  have hsub : n.primeFactors.image r ⊆ Finset.range w := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range]
    have hp' := h p hp
    unfold r
    omega
  have hinj : Set.InjOn r ↑n.primeFactors := by
    intro p hp q hq hpq
    have pp := (Nat.mem_primeFactors.mp hp).1
    have pq := (Nat.mem_primeFactors.mp hq).1
    have h₁ := h p hp
    have h₂ := h q hq
    have he : Nat.primeCounting p = Nat.primeCounting q := by
      unfold r at hpq
      omega
    unfold Nat.primeCounting Nat.primeCounting' at he
    rw [Nat.count_succ_eq_succ_count pp, Nat.count_succ_eq_succ_count pq] at he
    exact Nat.count_injective pp pq (Nat.succ.inj he)
  refine ⟨∑ i ∈ n.primeFactors.image r, 2 ^ i, ?_, ?_⟩
  · calc
      _ ≤ ∑ i ∈ Finset.range w, 2 ^ i := Finset.sum_le_sum_of_subset hsub
      _ < 2 ^ w := by
        clear h hsub hinj
        induction w with
        | zero => simp
        | succ w ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
  · rw [a, Nat.support_factorization, Finset.sum_image hinj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := h p hp
    unfold r
    rw [← pow_add]
    congr 1
    omega

/-- Uniform bound for inputs whose prime divisors fit into any four consecutive primes. -/
theorem four_ranks_terminate {n m : ℕ} (h : RankWindow n m 4) : (a^[7]) n = 0 := by
  obtain ⟨c, hc, he⟩ := window_mask h
  rw [show 7 = Nat.succ 6 from rfl, Function.iterate_succ_apply, he]
  exact mask_terminates m c (by have h15 : c < 16 := hc; omega)

/-- Seven iterations really can be necessary within a four-rank window. -/
theorem seven_is_sharp : RankWindow 231 1 4 ∧ (a^[6]) 231 = 1 ∧ (a^[7]) 231 = 0 := by
  constructor
  · unfold RankWindow
    decide +kernel
  · decide +kernel

/-- Exceptional odd masks below 32 for which the finite reduction leaves work. -/
def Residual (c : ℕ) : Prop := c = 19 ∨ c = 31 ∨ 32 ≤ c

set_option maxHeartbeats 2400000 in
private theorem extra (c : ℕ) (hc : c < 32) (h₁ : c ≠ 19) (h₂ : c ≠ 31) :
    (a^[6]) (2 * c) = 0 := by
  by_cases h : c ≤ 18
  · exact (small c h).2
  have hlo : 19 ≤ c := by omega
  interval_cases c <;> first | omega | decide +kernel

/-- In a five-rank block, all masks except two shifted masks are settled. -/
theorem five_ranks_alternatives {n m : ℕ} (h : RankWindow n m 5) :
    (a^[7]) n = 0 ∨
    (0 < m ∧ (a n = 2 ^ m * 19 ∨ a n = 2 ^ m * 31)) := by
  obtain ⟨c, hc, he⟩ := window_mask h
  have hc' : c < 32 := hc
  rw [show 7 = Nat.succ 6 from rfl, Function.iterate_succ_apply, he]
  cases m with
  | zero =>
    left
    rw [pow_zero, one_mul]
    interval_cases c <;> decide +kernel
  | succ m =>
    by_cases h₁ : c = 19
    · right; exact ⟨Nat.succ_pos m, Or.inl (by rw [h₁])⟩
    by_cases h₂ : c = 31
    · right; exact ⟨Nat.succ_pos m, Or.inr (by rw [h₂])⟩
    left
    have h6 := extra c hc' h₁ h₂
    rw [show 6 = Nat.succ 5 from rfl, Function.iterate_succ_apply] at h6 ⊢
    rw [collapse_two]
    exact h6

/-- The image of an odd input is even, including 1 mapping to 0. -/
theorem two_dvd_of_odd {n : ℕ} (hn : Odd n) : 2 ∣ a n := by
  rw [a, Nat.support_factorization]
  apply Finset.dvd_sum
  intro p hp
  obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have h₃ : 3 ≤ p := by
    have h₂ := pp.two_le
    rw [Nat.odd_iff] at hn
    by_cases h : p = 2
    · subst p
      omega
    omega
  have hπ : 2 ≤ Nat.primeCounting p :=
    le_trans (by decide +kernel : 2 ≤ Nat.primeCounting 3) (Nat.monotone_primeCounting h₃)
  exact dvd_pow_self _ (by omega)

private theorem from_step {n : ℕ} (h : ∃ k : ℕ, (a^[k]) (a n) = 0) :
    ∃ k : ℕ, (a^[k]) n = 0 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Exact reduction. Every remaining orbit can be studied at an even input
with exactly one factor of 2 and an odd cofactor in the residual family. -/
theorem target_iff_residual :
    target ↔ ∀ c : ℕ, Odd c → Residual c → ∃ k : ℕ, (a^[k]) (2 * c) = 0 := by
  refine ⟨fun h c _ _ => h (2 * c), ?_⟩
  intro h
  have even_case : ∀ n : ℕ, 2 ∣ n → ∃ k : ℕ, (a^[k]) n = 0 := by
    intro n hn
    by_cases hz : n = 0
    · exact ⟨0, hz⟩
    obtain ⟨e, c, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hz
    cases e with
    | zero =>
      simp only [pow_zero, one_mul] at hn
      rw [Nat.odd_iff] at hodd
      omega
    | succ e =>
      apply from_step
      rw [collapse_two]
      have hex : ∃ k : ℕ, (a^[k]) (2 * c) = 0 := by
        by_cases hres : Residual c
        · exact h c hodd hres
        unfold Residual at hres
        exact ⟨6, extra c (by omega) (by omega) (by omega)⟩
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk]
      decide +kernel
  intro n
  by_cases he : 2 ∣ n
  · exact even_case n he
  exact from_step (even_case (a n) (two_dvd_of_odd (by rw [Nat.odd_iff]; omega)))

/-- Counterexample to the stronger claim about visiting a prime in the OEIS comment.
It leaves the original zero-hitting statement intact. -/
theorem avoids_primes_25 :
    ¬ Nat.Prime 25 ∧ (∀ j : ℕ, 2 ^ j ≠ 25) ∧
    (∀ k : ℕ, ¬ Nat.Prime ((a^[k]) 25)) ∧ (a^[3]) 25 = 0 := by
  have h3 : (a^[3]) 25 = 0 := by decide +kernel
  refine ⟨by decide, ?_, ?_, h3⟩
  · intro j
    cases j with
    | zero => decide
    | succ e =>
      rw [pow_succ]
      omega
  · intro k
    by_cases h : k < 3
    · interval_cases k <;> decide +kernel
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Nat.add_comm, Function.iterate_add_apply, h3,
      Function.iterate_fixed (by decide +kernel : a 0 = 0)]
    decide

#print axioms avoids_primes_25
#print axioms collapse_two
#print axioms mask_terminates
#print axioms window_mask
#print axioms four_ranks_terminate
#print axioms seven_is_sharp
#print axioms five_ranks_alternatives
#print axioms two_dvd_of_odd
#print axioms target_iff_residual

end OeisA87207
