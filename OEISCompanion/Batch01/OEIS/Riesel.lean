/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0

The sequence definition and the statement below are adapted from
google-deepmind/formal-conjectures, FormalConjectures/OEIS/108129.lean,
revision 9c07ad104a66d835e6318480010d5c17f940adec.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

namespace OeisA108129

open Classical in
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0
  else if h : ∃ m, m ≠ 0 ∧ ((2 * n - 1) * 2 ^ m - 1).Prime then
    Nat.find h
  else
    -1

def target : Prop :=
  a 254602 = -1 ∧ (∀ n : ℕ, 1 ≤ n ∧ n < 254602 → a n ≠ -1)

/-- Unpack the sentinel without assuming that any exponent works. -/
theorem has_prime_iff (n : ℕ) (hn : n ≠ 0) :
    a n ≠ -1 ↔ ∃ m : ℕ, m ≠ 0 ∧ ((2*n-1)*2^m-1).Prime := by
  classical
  rw [a, if_neg hn]
  split
  · constructor
    · exact fun _ => by assumption
    · intro _
      omega
  · simp_all

private theorem finite_cover (r : ℕ) (hr : r < 24) :
    1 < Nat.gcd (509203 * 2^r - 1) 5592405 ∧
    Nat.gcd (509203 * 2^r - 1) 5592405 ≤ 241 := by
  interval_cases r <;> decide +kernel

private theorem power_reduction (m : ℕ) :
    2^m ≡ 2^(m % 24) [MOD 5592405] := by
  have h : 2^24 ≡ 1 [MOD 5592405] := by decide +kernel
  have t := (h.pow (m / 24)).mul_left (2 ^ (m % 24))
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div, one_pow, Nat.mul_one] at t
  exact t

/-- The same period-24 cover works for an entire arithmetic progression of odd k. -/
theorem covered_progression (t m : ℕ) :
    ¬((509203 + 11184810*t)*2^m-1).Prime := by
  let r := m % 24
  let d := Nat.gcd (509203 * 2^r - 1) 5592405
  have hd : 1 < d ∧ d ≤ 241 := finite_cover r (Nat.mod_lt _ (by decide))
  have hk : 509203 + 11184810*t ≡ 509203 [MOD 5592405] := by
    unfold Nat.ModEq
    omega
  have hc : (509203 + 11184810*t)*2^m ≡ 509203 * 2^r [MOD 5592405] :=
    hk.mul (power_reduction m)
  have hl : 509203 + 11184810*t ≤ (509203 + 11184810*t)*2^m :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hr : 509203 ≤ 509203 * 2^r := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hdiv : d ∣ (509203 + 11184810*t)*2^m - 1 :=
    ((hc.sub (show 1 ≤ (509203 + 11184810*t)*2^m by omega)
      (show 1 ≤ 509203*2^r by omega) (Nat.ModEq.refl 1)).dvd_iff
        (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)
  exact Nat.not_prime_of_dvd_of_ne hdiv (by omega) (by omega)

theorem riesel_sequence_progression (t : ℕ) : a (254602 + 5592405*t) = -1 := by
  by_contra hf
  obtain ⟨m, _, hp⟩ := (has_prime_iff _ (by omega : 254602 + 5592405*t ≠ 0)).mp hf
  rw [show 2 * (254602 + 5592405*t) - 1 = 509203 + 11184810*t by omega] at hp
  exact covered_progression t m hp

theorem first_conjunct : a 254602 = -1 := riesel_sequence_progression 0

theorem exact_remaining_obligation :
    target ↔ ∀ n : ℕ, 1 ≤ n ∧ n < 254602 →
      ∃ m : ℕ, m ≠ 0 ∧ ((2*n-1)*2^m-1).Prime := by
  constructor
  · intro h n hn
    exact (has_prime_iff n (by omega)).mp (h.2 n hn)
  · intro h
    exact ⟨first_conjunct, fun n hn => (has_prime_iff n (by omega)).mpr (h n hn)⟩

/-- Entries are (odd multiplier, exponent). The first coordinates come from
PrimeGrid's report of 4 August 2024. The second coordinates certify an obstruction. -/
def witnesses : List (ℕ × ℕ) :=
  [(23669,324), (31859,84), (38473,923), (46663,143), (67117,37), (74699,388),
   (81041,190), (121889,80), (129007,89), (143047,253), (161669,200), (206231,170),
   (215443,155), (226153,83), (234343,263), (245561,350), (250027,169), (315929,148),
   (319511,118), (324011,274), (325123,431), (327671,206), (336839,116), (342847,601),
   (344759,64), (362609,168), (363343,203), (364903,95), (365159,168), (368411,290),
   (371893,51), (384539,176), (386801,310), (397027,701), (409753,83), (444637,525),
   (470173,123), (474491,98), (477583,139), (485557,177), (494743,207)]

def candidates : List ℕ := witnesses.map Prod.fst

private def pack : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (k,m) :: xs => (k * 2^m - 1) * pack xs

private theorem pack_dvd {k m : ℕ} {xs : List (ℕ × ℕ)} (h : (k,m) ∈ xs) :
    k * 2^m - 1 ∣ pack xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rcases List.mem_cons.mp h with eq | tail
    · cases eq
      exact dvd_mul_of_dvd_left (dvd_refl _) _
    · exact dvd_mul_of_dvd_right (ih tail) _

/-- Balanced product over low < d ≤ low + 2^size of 2^d − 1. -/
private def group (low : ℕ) : ℕ → ℕ
  | 0 => 2^(low+1)-1
  | s+1 => group low s * group (low+2^s) s

private theorem group_dvd (s low d : ℕ) (hlo : low < d) (hhi : d ≤ low+2^s) :
    2^d-1 ∣ group low s := by
  induction s generalizing low with
  | zero =>
    rw [pow_zero] at hhi
    rw [show d = low + 1 by omega]
    exact dvd_refl _
  | succ s ih =>
    rw [pow_succ] at hhi
    rw [group]
    by_cases h : d ≤ low + 2^s
    · exact dvd_mul_of_dvd_left (ih low hlo h) _
    · exact dvd_mul_of_dvd_right (ih (low + 2^s) (by omega) (by omega)) _

private theorem all_positive : ∀ x ∈ witnesses, 0 < x.2 := by
  simp [witnesses]

private theorem certificate : Nat.Coprime (pack witnesses) (group 0 14) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  decide +kernel

/-- For each listed k, there is an exponent at which every prime divisor
has multiplicative order of 2 greater than 16384. -/
theorem low_order_obstruction (k : ℕ) (hk : k ∈ candidates) :
    ∃ m : ℕ, 0 < m ∧ ∀ d : ℕ, 1 ≤ d → d ≤ 16384 →
      Nat.Coprime (k * 2^m - 1) (2^d - 1) := by
  obtain ⟨⟨x,m⟩, hm, eq⟩ := List.mem_map.mp hk
  change x = k at eq
  subst x
  refine ⟨m, all_positive (k,m) hm, fun d lo hi => ?_⟩
  exact Nat.Coprime.of_dvd (pack_dvd hm) (group_dvd 14 0 d lo hi) certificate

/-- No covering restricted to divisors of 2^d − 1, d ≤ 16384, settles these cases. -/
theorem no_small_order_cover (k : ℕ) (hk : k ∈ candidates) :
    ¬(∀ m : ℕ, 0 < m → ∃ p d : ℕ,
      1 < p ∧ 1 ≤ d ∧ d ≤ 16384 ∧ p ∣ k * 2^m - 1 ∧ p ∣ 2^d - 1) := by
  intro hcover
  obtain ⟨m, hm, hcop⟩ := low_order_obstruction k hk
  obtain ⟨p, d, hp, hlo, hhi, ha, hb⟩ := hcover m hm
  have hc : Nat.Coprime p (2^d - 1) := Nat.Coprime.of_dvd_left ha (hcop d hlo hhi)
  have := hc.eq_one_of_dvd hb
  omega

#print axioms has_prime_iff
#print axioms covered_progression
#print axioms riesel_sequence_progression
#print axioms first_conjunct
#print axioms exact_remaining_obligation
#print axioms low_order_obstruction
#print axioms no_small_order_cover

end OeisA108129
