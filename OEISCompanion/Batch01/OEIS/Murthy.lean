/-
The two definitions of a are adapted from FormalConjectures/OEIS/109908.lean
and 109909.lean, revision 9c07ad104a66d835e6318480010d5c17f940adec.
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
The original questions are propositions. All proofs in this file are separate.
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace OeisA109908

def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.sup id

def target : Prop := ∀ n > 3, a n > 0

end OeisA109908

namespace OeisA109909

def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.card

def target : Prop := ∀ n > 3, a n > 0

end OeisA109909

namespace Murthy

def F (n k : ℕ) := k * (n - k) - 1

def Hit (n : ℕ) : Prop := ∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧ (F n k).Prime

def First (n r : ℕ) : Prop :=
  1 ≤ r ∧ 2*r ≤ n ∧ (F n r).Prime ∧ ∀ j, 1 ≤ j → j < r → ¬ (F n j).Prime

theorem max_iff (n : ℕ) : 0 < OeisA109908.a n ↔ Hit n := by
  unfold OeisA109908.a
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨p,hp,_⟩
    obtain ⟨hmem,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
    exact ⟨k, h1, by omega, hpr⟩
  · rintro ⟨k,h1,h2,hpr⟩
    exact ⟨F n k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨h1, by omega⟩, rfl⟩, hpr⟩, hpr.pos⟩

theorem count_iff (n : ℕ) : 0 < OeisA109909.a n ↔ Hit n := by
  unfold OeisA109909.a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hmem,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
    by_cases h : 2*k ≤ n
    · exact ⟨k,h1,h,hpr⟩
    · refine ⟨n-k, by omega, by omega, ?_⟩
      unfold F
      rw [show n - (n - k) = k by omega, Nat.mul_comm]
      exact hpr
  · rintro ⟨k,h1,h2,hpr⟩
    exact ⟨F n k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨k, Finset.mem_Ico.mpr ⟨h1, by omega⟩, rfl⟩, hpr⟩⟩

theorem targets_iff : OeisA109908.target ↔ OeisA109909.target := by
  unfold OeisA109908.target OeisA109909.target
  simp only [gt_iff_lt, max_iff, count_iff]

theorem shifted_prime (p : ℕ) (hp : p.Prime) :
    0 < OeisA109908.a (p + 2) ∧ 0 < OeisA109909.a (p + 2) := by
  rw [max_iff, count_iff, and_self]
  exact ⟨1, le_rfl, by omega, by simpa [F] using hp⟩

private theorem shift {b j : ℕ} (hj : 1 ≤ j) (hjb : j < b) (x : ℕ) :
    F (b+x) j = F b j + j*x := by
  have hp : 0 < j*(b-j) := Nat.mul_pos hj (by omega)
  unfold F
  rw [show b + x - j = b - j + x by omega, Nat.mul_add]
  omega

/-- A seed congruence that kills every earlier position, but leaves the r-th
progression primitive, produces arbitrarily large examples by Dirichlet. -/
private theorem progression (r b m N : ℕ) (hr : 1 ≤ r) (hb : r < b) (hm : 0 < m)
    (hc : (F b r).Coprime (r*m))
    (kill : ∀ j, 1 ≤ j → j < r → ∃ d, 1 < d ∧ d ∣ m ∧ d ∣ F b j) :
    ∃ n, N < n ∧ 3 < n ∧ First n r ∧ n ≡ b [MOD m] := by
  let B := N + 2*r + 4
  have hq := Nat.mul_pos hr hm
  obtain ⟨p,hp,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (F b r + r*m*B) hq.ne' hc
  obtain ⟨t,ht⟩ := hmod.symm.dvd'
  have hbt : B < t := Nat.lt_of_mul_lt_mul_left (a := r*m) (by omega)
  have hmt : t ≤ m*t := by simpa using Nat.mul_le_mul_right t hm
  have hx : 0 < m*t := by unfold B at hbt; omega
  refine ⟨b + m*t, by unfold B at hbt; omega, by unfold B at hbt; omega,
    ⟨hr, by unfold B at hbt; omega, ?_, ?_⟩, ?_⟩
  · rw [shift hr hb, ← Nat.mul_assoc, show F b r + r*m*t = p by omega]
    exact hprime
  · intro j hj hjr hpr
    obtain ⟨d,hd,hdm,hdj⟩ := kill j hj hjr
    rw [shift hj (by omega)] at hpr
    have hdvd : d ∣ F b j + j*(m*t) :=
      dvd_add hdj (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdm t) j)
    have hpos : 0 < F b j := by
      have hjb : 2 ≤ b - j := by omega
      have h2 := Nat.mul_le_mul hj hjb
      unfold F
      omega
    have hle := Nat.le_of_dvd hpos hdj
    have hlarge := Nat.mul_pos hj hx
    rcases hpr.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

  · exact Nat.ModEq.add_left b (dvd_mul_right m t).modEq_zero_nat |>.trans (by simp [Nat.ModEq])

private theorem large_seed (r m N : ℕ) (hr : 1 ≤ r) (hm : 0 < m)
    (kill : ∀ j, 1 ≤ j → j < r → ∃ d, 1 < d ∧ d ∣ m ∧ d ∣ F (r+m) j) :
    ∃ n, N < n ∧ 3 < n ∧ First n r ∧ n ≡ r [MOD m] := by
  have hq : 1 ≤ r*m := Nat.mul_pos hr hm
  have hc : (F (r+m) r).Coprime (r*m) := by
    simpa only [F, Nat.add_sub_cancel_left] using
      (Nat.coprime_self_sub_left hq).mpr (Nat.coprime_one_left (r*m))
  obtain ⟨n,h1,h2,h3,h4⟩ := progression r (r+m) m N hr (by omega) hm hc kill
  exact ⟨n,h1,h2,h3,h4.trans (by simp [Nat.ModEq])⟩

/-- For r at least four one may additionally require n to be congruent to r
modulo any prescribed positive q. -/
theorem prescribe_mod (r q N : ℕ) (h : 4 ≤ r) (hq : 0 < q) :
    ∃ n, N < n ∧ 3 < n ∧ First n r ∧ n ≡ r [MOD q] := by
  let m := (r*r).factorial * q
  have hmp := Nat.mul_pos (Nat.factorial_pos (r*r)) hq
  have hdiv : q ∣ m := dvd_mul_left _ _
  suffices H : ∃ n, N < n ∧ 3 < n ∧ First n r ∧ n ≡ r [MOD m] by
    obtain ⟨n,h1,h2,h3,h4⟩ := H
    exact ⟨n,h1,h2,h3,h4.of_dvd hdiv⟩
  have hr : 1 ≤ r := by omega
  apply large_seed r m N hr hmp
  intro j hj hjr
  have hmul : r - 1 ≤ j * (r-j) := by
    have hid : j * (r-j) = (r-1) + (j-1) * (r-j-1) := by
      have he : j * (r-j) = (j-1+1) * (r-j-1+1) := by
        rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel (show 1 ≤ r-j by omega)]
      rw [he, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hlarge : 1 < F r j := by unfold F; omega
  have hle : F r j ≤ r*r := Nat.le_trans (Nat.sub_le _ _)
    (Nat.mul_le_mul hjr.le (Nat.sub_le r j))
  have hd : F r j ∣ m := dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) hle) q
  exact ⟨F r j, hlarge, hd, by
    rw [shift hj hjr]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_right hd j)⟩


/-- Every prescribed positive index is the *first* prime witness for
arbitrarily large n. This does not assert the existence of a witness at every n. -/
theorem prescribe_first (r N : ℕ) (hr : 1 ≤ r) :
    ∃ n, N < n ∧ 3 < n ∧ First n r := by
  by_cases h : r < 4
  · interval_cases r
    · suffices H : ∃ n, N < n ∧ 3 < n ∧ First n 1 ∧ n ≡ 1 [MOD 1] by
        obtain ⟨n,h1,h2,h3,_⟩ := H
        exact ⟨n,h1,h2,h3⟩
      apply large_seed 1 1 N le_rfl (by decide)
      intro j h1 h2
      omega
    · suffices H : ∃ n, N < n ∧ 3 < n ∧ First n 2 ∧ n ≡ 2 [MOD 3] by
        obtain ⟨n,h1,h2,h3,_⟩ := H
        exact ⟨n,h1,h2,h3⟩
      apply large_seed 2 3 N (by decide) (by decide)
      intro j h1 h2
      have : j = 1 := by omega
      subst j
      exact ⟨3, by decide, by decide, by decide⟩
    · suffices H : ∃ n, N < n ∧ 3 < n ∧ First n 3 ∧ n ≡ 20 [MOD 21] by
        obtain ⟨n,h1,h2,h3,_⟩ := H
        exact ⟨n,h1,h2,h3⟩
      apply progression 3 20 21 N (by decide) (by decide) (by decide) (by decide)
      intro j h1 h2
      interval_cases j
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨7, by decide, by decide, by decide⟩
  · obtain ⟨n,h1,h2,h3,_⟩ := prescribe_mod r 1 N (by omega) (by decide)
    exact ⟨n,h1,h2,h3⟩

theorem infinitely_many_first (r : ℕ) (hr : 1 ≤ r) :
    Set.Infinite {n : ℕ | 3 < n ∧ First n r ∧
      0 < OeisA109908.a n ∧ 0 < OeisA109909.a n} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n,hn,h3,hfirst⟩ := prescribe_first r N hr
  have hit : Hit n := ⟨r, hfirst.1, hfirst.2.1, hfirst.2.2.1⟩
  exact ⟨n, ⟨h3, hfirst, (max_iff n).mpr hit, (count_iff n).mpr hit⟩, hn⟩

/-- In every arithmetic progression there are infinitely many successful n
for which all of the first K possible witnesses fail. -/
theorem delayed_in_every_progression (a q K : ℕ) (hq : 0 < q) :
    Set.Infinite {n : ℕ | n ≡ a [MOD q] ∧ 3 < n ∧
      0 < OeisA109908.a n ∧ 0 < OeisA109909.a n ∧
      ∀ j, 1 ≤ j → j ≤ K → ¬ (F n j).Prime} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let r := a + q * (K+4)
  have hb := Nat.mul_le_mul_right (K+4) hq
  have hr : K+4 ≤ r := by unfold r; omega
  obtain ⟨n,hn,h3,hf,hm⟩ := prescribe_mod r q N (by omega) hq
  have hit : Hit n := ⟨r, hf.1, hf.2.1, hf.2.2.1⟩
  have he : r ≡ a [MOD q] := by simp [r, Nat.ModEq]
  exact ⟨n, ⟨hm.trans he, h3, (max_iff n).mpr hit, (count_iff n).mpr hit,
    fun j hj hK => hf.2.2.2 j hj (by omega)⟩, hn⟩

end Murthy

#print axioms Murthy.targets_iff
#print axioms Murthy.shifted_prime
#print axioms Murthy.prescribe_first
#print axioms Murthy.infinitely_many_first
#print axioms Murthy.prescribe_mod
#print axioms Murthy.delayed_in_every_progression
