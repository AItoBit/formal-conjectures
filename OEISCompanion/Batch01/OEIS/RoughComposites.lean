/-
Sequence definition and target adapted from FormalConjectures/OEIS/119563.lean
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
The proofs below concern a partial result, not the primality question.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OeisA119563

def a (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 2 ^ n - 1
def target : Prop := Set.Infinite {n : ℕ | (a n).Prime}

private theorem add_one (n : ℕ) : a n + 1 = 2 ^ (2 ^ n) + 2 ^ n := by
  unfold a
  apply Nat.sub_add_cancel
  exact (Nat.le_add_left _ _).trans' (Nat.pow_pos (by decide))

private theorem mod_four {n : ℕ} (hn : 2 ≤ n) : a n % 4 = 3 := by
  have h₁ : 4 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn
  have h₂ : 4 ∣ 2 ^ (2 ^ n) :=
    Nat.pow_dvd_pow 2 (hn.trans Nat.lt_two_pow_self.le)
  have h : 4 ∣ a n + 1 := by rw [add_one]; exact dvd_add h₂ h₁
  omega

private theorem three_factor {m : ℕ} (hm : m % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hp : m.Prime
    · exact ⟨m, hp, hm, dvd_refl m⟩
    obtain ⟨d, hd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨u, he⟩ := hd
    have hu : u < m := by nlinarith
    have hor : d % 4 = 3 ∨ u % 4 = 3 := by
      by_contra! hc
      rw [he, Nat.mul_mod] at hm
      have h₁ : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 := by omega
      rcases h₁ with h | h | h <;> rw [h] at hm <;> omega
    rcases hor with h | h
    · obtain ⟨p, hp, h3, hpd⟩ := ih d hdlt h
      exact ⟨p, hp, h3, hpd.trans ⟨u, he⟩⟩
    · obtain ⟨p, hp, h3, hpu⟩ := ih u hu h
      exact ⟨p, hp, h3, hpu.trans ⟨d, he.trans (Nat.mul_comm _ _)⟩⟩

private theorem two_period {q s : ℕ} (hq : Odd q) (hd : q.totient ∣ s) :
    2 ^ s ≡ 1 [MOD q] := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hq)).pow k

private theorem fermat {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p - 1 ∣ s) :
    2 ^ s ≡ 1 [MOD p] :=
  two_period (hp.odd_of_ne_two hp2) (by rwa [Nat.totient_prime hp])

private theorem shift {p n s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p - 1 ∣ s) :
    2 ^ (n + s) ≡ 2 ^ n [MOD p] := by
  rw [pow_add]
  simpa only [mul_one] using (fermat hp hp2 hd).mul_left (2 ^ n)

/-- Each index multiple of B! starting from 2 avoids every prime up to B.
This is the avoidance argument of formal-conjectures PR 10242, rederived here. -/
theorem avoids {n B q : ℕ} (hn : 2 ≤ n) (h : B.factorial ∣ n)
    (hq : q.Prime) (hqB : q ≤ B) : ¬ q ∣ a n := by
  by_cases hq2 : q = 2
  · subst q
    have := mod_four hn
    omega
  have hq0 := hq.two_le
  have hpow := fermat hq hq2 ((Nat.dvd_factorial (by omega) (by omega)).trans h)
  have heq : a n ≡ 2 ^ (2 ^ n) [MOD q] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [add_one]
    exact hpow.add_left _
  intro hd
  have hdiv := hq.dvd_of_dvd_pow ((heq.dvd_iff (dvd_refl q)).mp hd)
  exact hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q hdiv).resolve_left hq.ne_one)

/-- Lift a divisor along a whole arithmetic progression, even in the nested exponent. -/
theorem lift_factor {p n s : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hn : 0 < n)
    (hd : p ∣ a n) (hs₁ : p - 1 ∣ s) (hs₂ : (p / 2).totient ∣ s) :
    p ∣ a (n + s) := by
  have hp2 : p ≠ 2 := by omega
  have ho : Odd (p / 2) := ⟨p / 4, by omega⟩
  have hm : 2 ^ (n + s) ≡ 2 ^ n [MOD p - 1] := by
    have hh := ((two_period ho hs₂).mul_left' 2).mul_left (2 ^ (n - 1))
    rw [show 2 * (p / 2) = p - 1 by omega, ← mul_assoc, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hn, mul_one, ← pow_add] at hh
    exact hh
  have hbig : 2 ^ (2 ^ (n + s)) ≡ 2 ^ (2 ^ n) [MOD p] := by
    have hle : 2 ^ n ≤ 2 ^ (n + s) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
    rw [hu] at hm ⊢
    exact shift hp hp2 (Nat.add_modEq_left_iff.mp hm)
  have heq : a (n + s) ≡ a n [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [add_one, add_one]
    exact hbig.add (shift hp hp2 hs₁)
  exact (heq.dvd_iff (dvd_refl p)).mpr hd

/-- For every B there is a whole arithmetic progression of composite terms
with no prime factor at most B and a common prime divisor p > B, p = 3 mod 4. -/
theorem rough_composite_progression (B : ℕ) :
    ∃ n d p : ℕ, 0 < d ∧ p.Prime ∧ B < p ∧ p % 4 = 3 ∧
      ∀ t : ℕ, p ∣ a (n + d * t) ∧ ¬ (a (n + d * t)).Prime ∧
        B < (a (n + d * t)).minFac := by
  let r := B.factorial * 2
  have hB := Nat.factorial_pos B
  have hr : 2 ≤ r := by unfold r; omega
  have hrB : B.factorial ∣ r := dvd_mul_right _ _
  obtain ⟨p, hp, h3, hd⟩ := three_factor (mod_four hr)
  have hpB : B < p := lt_of_not_ge fun h => avoids hr hrB hp h hd
  have hp0 : 0 < p - 1 := by omega
  have ht : 0 < (p / 2).totient := Nat.totient_pos.mpr (by omega)
  let d := B.factorial * (p - 1) * (p / 2).totient * (p + 1)
  have hd0 : 0 < d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hp0) ht) (by omega)
  have hdp : p < d := Nat.le_of_dvd hd0 (show p + 1 ∣ d from dvd_mul_left _ _)
  have h₁ : p - 1 ∣ d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have h₂ : (p / 2).totient ∣ d := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₃ : B.factorial ∣ d :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  refine ⟨r + d, d, p, hd0, hp, hpB, h3, ?_⟩
  intro t
  have hdvd : p ∣ a (r + d + d * t) := by
    rw [Nat.add_assoc]
    exact lift_factor hp h3 (by omega) hd
      (dvd_add h₁ (dvd_mul_of_dvd_left h₁ _)) (dvd_add h₂ (dvd_mul_of_dvd_left h₂ _))
  have hlt : p < a (r + d + d * t) := by
    have := Nat.lt_two_pow_self (n := r + d + d * t)
    have := Nat.lt_two_pow_self (n := 2 ^ (r + d + d * t))
    unfold a
    omega
  refine ⟨hdvd, Nat.not_prime_of_dvd_of_lt hdvd hp.two_le hlt, ?_⟩
  apply lt_of_not_ge
  intro hsmall
  exact avoids (by omega) (dvd_add (dvd_add hrB h₃) (dvd_mul_of_dvd_left h₃ _))
    (Nat.minFac_prime (by omega)) hsmall (Nat.minFac_dvd _)

theorem infinitely_many_rough_composites (B : ℕ) :
    Set.Infinite {n : ℕ | ¬ (a n).Prime ∧ B < (a n).minFac} := by
  obtain ⟨n, d, _, hd, _, _, _, h⟩ := rough_composite_progression B
  apply Set.infinite_of_forall_exists_gt
  intro b
  refine ⟨n + d * (b + 1), (h (b + 1)).2, ?_⟩
  have := Nat.mul_le_mul_right (b + 1) hd
  omega

#print axioms rough_composite_progression
#print axioms infinitely_many_rough_composites

end OeisA119563
