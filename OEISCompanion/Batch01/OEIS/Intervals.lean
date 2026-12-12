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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Bertrand

/-!
# A110835 and a reduction to a narrow band of rows

Sequence from FormalConjectures/OEIS/110835.lean at
9c07ad104a66d835e6318480010d5c17f940adec.
The target is a proposition. The equivalences below do not settle it.
-/

namespace OeisA110835

noncomputable def a (n : ℕ) : ℕ :=
  let IsPrimeFreeInterval (m : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1))
  let s : Set ℕ := {m : ℕ | m > 0 ∧ IsPrimeFreeInterval m}
  sInf s

def target : Prop := ∀ n > 0, a n ≥ n

def hits (P : ℕ → Prop) (n m : ℕ) : Prop :=
  ∃ p, P p ∧ n * m ≤ p ∧ p ≤ n * (m + 1)

def bad (n : ℕ) : Set ℕ :=
  {m : ℕ | m > 0 ∧ ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1))}

/-- A factorial construction makes the minimum defining the sequence genuine. -/
theorem bad_nonempty {n : ℕ} (hn : 0 < n) : (bad n).Nonempty := by
  let f := (3 * n).factorial
  refine ⟨f + 2, by omega, ?_⟩
  intro p hp h
  have hlo : n * f + 2 * n ≤ p := by linarith only [h.1]
  have hhi : p ≤ n * f + 3 * n := by linarith only [h.2]
  have hpos : 0 < n * f := Nat.mul_pos hn (Nat.factorial_pos _)
  have hd : p - n * f ∣ f := Nat.dvd_factorial (by omega) (by omega)
  have hd' : p - n * f ∣ p := by
    have he : p - n * f + n * f = p := Nat.sub_add_cancel (by omega)
    have ha := Nat.dvd_add (dvd_refl (p - n * f)) (dvd_mul_of_dvd_right hd n)
    rwa [he] at ha
  exact Nat.not_prime_of_dvd_of_lt hd' (by omega) (by omega) hp

theorem lower_bound_iff {n b : ℕ} (hn : 0 < n) :
    b ≤ a n ↔ ∀ m, 0 < m → m < b → hits Nat.Prime n m := by
  constructor
  · intro ha m hm hmb
    by_contra h
    have hbad : m ∈ bad n := by
      refine ⟨hm, ?_⟩
      exact fun p hp hmem => h ⟨p, hp, hmem⟩
    have hle : a n ≤ m := Nat.sInf_le hbad
    omega
  · intro h
    have hbad : a n ∈ bad n := Nat.sInf_mem (bad_nonempty hn)
    by_contra! hlt
    obtain ⟨p, hp, hmem⟩ := h (a n) hbad.1 hlt
    exact hbad.2 p hp hmem

/-- Bertrand's postulate rules out the first positive index uniformly. -/
theorem two_le_a {n : ℕ} (hn : 0 < n) : 2 ≤ a n := by
  apply (lower_bound_iff hn).mpr
  intro m hm hlt
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  have : m = 1 := by omega
  subst m
  exact ⟨p, hp, by simpa using hlo.le, by simpa [Nat.mul_comm] using hhi⟩

/-- Use factors k+t and k−t to start an aligned interval at most 2t after x. -/
theorem square_window {x : ℕ} (hx : 0 < x) :
    let k := Nat.sqrt x + 1
    ∃ i j : ℕ, 0 < j ∧ j < i ∧ i ≤ k + Nat.sqrt (2 * k) ∧
      i ≤ j + 2 * Nat.sqrt (2 * i) ∧ x ≤ i * j ∧
      i * (j + 1) ≤ x + k + 3 * Nat.sqrt (2 * k) := by
  let k := Nat.sqrt x + 1
  let t := Nat.sqrt (k * k - x)
  have hr : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le _
  have hk : x < k * k := Nat.lt_succ_sqrt _
  have ht : 0 < t := Nat.le_sqrt.mpr (by omega)
  have htk : t < k := Nat.sqrt_lt.mpr (by omega)
  have ht2 : t ≤ Nat.sqrt (2 * k) := by
    apply Nat.sqrt_le_sqrt
    have : k * k ≤ x + 2 * k := by
      unfold k
      linarith only [hr]
    omega
  have hti : t ≤ Nat.sqrt (2 * (k + t)) := ht2.trans (Nat.sqrt_le_sqrt (by omega))
  have htlo : t * t ≤ k * k - x := Nat.sqrt_le _
  have hthi : k * k - x < (t + 1) * (t + 1) := Nat.lt_succ_sqrt _
  have he : (k + t) * (k - t) + t * t = k * k := by
    have hz := congrArg (fun y : ℕ => (k + t) * y) (Nat.sub_add_cancel htk.le)
    linarith only [hz]
  refine ⟨k + t, k - t, by omega, by omega, Nat.add_le_add_left ht2 k, by omega, by omega, ?_⟩
  have hu : k * k < x + (t + 1) * (t + 1) := by omega
  change (k + t) * (k - t + 1) ≤ x + k + 3 * Nat.sqrt (2 * k)
  linarith only [hu, he, ht2]

/-- Locate a narrower interval near the diagonal inside each distant interval. -/
theorem subinterval {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (hfar : m + 6 * Nat.sqrt (2 * n) < n) :
    ∃ i j : ℕ, 0 < j ∧ j < i ∧ i < n ∧ i ≤ j + 2 * Nat.sqrt (2 * i) ∧
      n * m ≤ i * j ∧ i * (j + 1) ≤ n * (m + 1) := by
  let r := Nat.sqrt (n * m)
  let k := r + 1
  have hpos : 0 < n * m := Nat.mul_pos (by omega) hm
  have hr : r * r ≤ n * m := Nat.sqrt_le _
  have hr2 : 2 * r ≤ n + m := by
    by_contra! hf
    have hs := Nat.mul_self_lt_mul_self hf
    have h1 := Nat.mul_le_mul_right (n - m) hmn.le
    have h2 := congrArg (fun x : ℕ => n * x) (Nat.sub_add_cancel hmn.le)
    have h3 := congrArg (fun x : ℕ => m * x) (Nat.sub_add_cancel hmn.le)
    linarith only [hs, hr, h1, h2, h3]
  obtain ⟨i, j, hj, hji, hi, hb, hlo, hhi⟩ := square_window hpos
  change i ≤ k + Nat.sqrt (2 * k) at hi
  change i * (j + 1) ≤ n * m + k + 3 * Nat.sqrt (2 * k) at hhi
  have htn : Nat.sqrt (2 * k) ≤ Nat.sqrt (2 * n) := Nat.sqrt_le_sqrt (by omega)
  have ht : 0 < Nat.sqrt (2 * k) := Nat.le_sqrt.mpr (by omega)
  have hdis : k + 3 * Nat.sqrt (2 * k) ≤ n := by omega
  refine ⟨i, j, hj, hji, by omega, hb, hlo, ?_⟩
  rw [Nat.mul_add n m 1, Nat.mul_one]
  omega

/-- A band of square-root order is unavoidable for a pure containment argument.
If a row contains a row of smaller width, its distance from the diagonal
satisfies this lower bound. -/
theorem subinterval_barrier {n m i j : ℕ} (hm : 0 < m) (hmn : m < n) (hji : j < i)
    (hin : i < n) (hl : n * m ≤ i * j) (hu : i * (j + 1) ≤ n * (m + 1)) :
    4 * n ≤ (n - m + 1) ^ 2 := by
  let s := n - i
  let d := n - m
  have hs : 0 < s := by omega
  have hs' : i + s = n := by omega
  have hd' : m + d = n := by omega
  have hmj : m < j := by
    by_contra! hjm
    have h₁ := Nat.mul_le_mul_left i hjm
    have h₂ := (Nat.mul_lt_mul_right hm).mpr hin
    omega
  have hsm : s * (m + 1) < s * i := (Nat.mul_lt_mul_left hs).mpr (by omega)
  have hjs : j < m + s := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < i)).mp
    rw [← hs'] at hu
    linarith only [hu, hsm]
  have hmul := Nat.mul_le_mul_left i (show j + 1 ≤ m + s from hjs)
  have hid := congrArg (fun z : ℕ => z * s) (show i + s = m + d by omega)
  have hb : n + s * s ≤ s * (d + 1) := by
    rw [← hs'] at hl ⊢
    linarith only [hl, hmul, hid]
  have ham (a b : ℕ) (hab : a ≤ b) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    have h1 := Nat.mul_le_mul_right (b - a) hab
    have h2 := congrArg (fun x : ℕ => b * x) (Nat.sub_add_cancel hab)
    have h3 := congrArg (fun x : ℕ => a * x) (Nat.sub_add_cancel hab)
    linarith only [h1, h2, h3]
  change 4 * n ≤ (d + 1) ^ 2
  rcases le_total (2 * s) (d + 1) with h | h
  · linarith only [hb, ham _ _ h]
  · linarith only [hb, ham _ _ h]

#print axioms subinterval_barrier

/-- The same equivalence holds for any predicate on natural numbers and any cutoff. -/
theorem rows_iff_band (P : ℕ → Prop) (N : ℕ) :
    (∀ n ≤ N, ∀ m, 0 < m → m < n → hits P n m) ↔
    (∀ n ≤ N, ∀ m, 0 < m → m < n → n ≤ m + 6 * Nat.sqrt (2 * n) → hits P n m) := by
  constructor
  · exact fun h n hn m hm hmn _ => h n hn m hm hmn
  · intro h n hn m hm hmn
    by_cases near : n ≤ m + 6 * Nat.sqrt (2 * n)
    · exact h n hn m hm hmn near
    obtain ⟨i, j, hj, hji, hin, hb, hlo, hhi⟩ := subinterval hm hmn (by omega)
    obtain ⟨p, hp, hl, hu⟩ := h i (by omega) j hj hji (by omega)
    exact ⟨p, hp, hlo.trans hl, hu.trans hhi⟩

/-- The exact target reduces to the rows within six square-root widths. -/
theorem target_iff_band :
    target ↔ ∀ n m : ℕ, 0 < m → m < n → n ≤ m + 6 * Nat.sqrt (2 * n) →
      hits Nat.Prime n m := by
  constructor
  · intro h n m hm hmn _
    have hn : 0 < n := by omega
    exact (lower_bound_iff hn).mp (h n hn) m hm hmn
  · intro h n hn
    apply (lower_bound_iff hn).mpr
    exact (rows_iff_band Nat.Prime n).mpr (fun i _ => h i) n le_rfl

/-- Sierpiński H1 uses a strict left endpoint and includes the row starting at one. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m < n, ∃ p : ℕ, p.Prime ∧ n * m < p ∧ p ≤ n * (m + 1)

private theorem composite_product {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    ¬ (u * v).Prime := by
  apply Nat.not_prime_of_dvd_of_lt (dvd_mul_right u v) hu
  simpa using (Nat.mul_lt_mul_left (by omega : 0 < u)).mpr (by omega : 1 < v)

theorem target_iff_H1 : target ↔ H1 := by
  constructor
  · intro h n hn m hm
    by_cases h0 : m = 0
    · subst m
      exact ⟨2, Nat.prime_two, by simp, by simpa using hn⟩
    by_cases h1 : m = 1
    · subst m
      obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
      exact ⟨p, hp, by simpa using hlo, by simpa [Nat.mul_comm] using hhi⟩
    have hpos : 0 < n := by omega
    obtain ⟨p, hp, hl, hu⟩ :=
      (lower_bound_iff hpos).mp (h n hpos) m (by omega) hm
    refine ⟨p, hp, lt_of_le_of_ne hl ?_, hu⟩
    intro he
    exact composite_product hn (by omega : 2 ≤ m) (he.symm ▸ hp)
  · intro h n hn
    apply (lower_bound_iff hn).mpr
    intro m hm hmn
    obtain ⟨p, hp, hl, hu⟩ := h n (by omega) m hmn
    exact ⟨p, hp, hl.le, hu⟩

/-- The two highest rows give both open intervals of Oppermann's conjecture. -/
theorem oppermann_of_target (h : target) (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k * k < p ∧ p < k * (k + 1) ∧
      k * (k + 1) < q ∧ q < (k + 1) * (k + 1) := by
  have hk1 : 2 ≤ k + 1 := by omega
  have rows := target_iff_H1.mp h (k + 1) hk1
  obtain ⟨p, hp, hp1, hp2⟩ := rows (k - 1) (by omega)
  obtain ⟨q, hq, hq1, hq2⟩ := rows k (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mul_comm (k + 1) k] at hp2
  rw [Nat.mul_comm (k + 1) k] at hq1
  have he := congrArg (fun x : ℕ => (k + 1) * x) (Nat.sub_add_cancel (by omega : 1 ≤ k))
  have hp0 : k * k ≤ p := by linarith only [he, hp1]
  refine ⟨p, q, hp, hq, lt_of_le_of_ne hp0 ?_, lt_of_le_of_ne hp2 ?_,
    hq1, lt_of_le_of_ne hq2 ?_⟩
  · exact fun heq => composite_product hk hk (heq.symm ▸ hp)
  · exact fun heq => composite_product hk hk1 (heq ▸ hp)
  · exact fun heq => composite_product hk1 hk1 (heq ▸ hq)

/-- Endpoints of admissible intervals lying entirely on or after x. -/
def ends (x : ℕ) : Set ℕ :=
  {y | ∃ i j : ℕ, 0 < j ∧ j < i ∧ x ≤ i * j ∧ y = i * (j + 1)}

noncomputable def threshold (x : ℕ) : ℕ := sInf (ends x)

theorem threshold_mem {x : ℕ} (hx : 0 < x) : threshold x ∈ ends x := by
  obtain ⟨i, j, hj, hji, _, _, hlo, _⟩ := square_window hx
  exact Nat.sInf_mem (s := ends x) ⟨i * (j + 1), i, j, hj, hji, hlo, rfl⟩

/-- Bounds on the threshold, to fourth-root accuracy. -/
theorem threshold_bounds {x : ℕ} (hx : 0 < x) :
    let k := Nat.sqrt x + 1
    x + k ≤ threshold x ∧ threshold x ≤ x + k + 3 * Nat.sqrt (2 * k) := by
  constructor
  · obtain ⟨i, j, hj, hji, hlo, he⟩ := threshold_mem hx
    have hi : 0 < i := by omega
    have hs : Nat.sqrt x < i :=
      Nat.sqrt_lt.mpr (lt_of_le_of_lt hlo ((Nat.mul_lt_mul_left hi).mpr hji))
    rw [he, Nat.mul_add, Nat.mul_one]
    omega
  · obtain ⟨i, j, hj, hji, _, _, hlo, hhi⟩ := square_window hx
    have hm : i * (j + 1) ∈ ends x := ⟨i, j, hj, hji, hlo, rfl⟩
    exact (Nat.sInf_le hm).trans hhi

/-- Exact one-variable criterion with a threshold independent of primality. -/
theorem target_iff_threshold :
    target ↔ ∀ x : ℕ, 0 < x → ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ p ≤ threshold x := by
  constructor
  · intro h x hx
    obtain ⟨i, j, hj, hji, hlo, he⟩ := threshold_mem hx
    have hi : 0 < i := by omega
    obtain ⟨p, hp, hl, hu⟩ := (lower_bound_iff hi).mp (h i hi) j hj hji
    exact ⟨p, hp, hlo.trans hl, he.symm ▸ hu⟩
  · intro h n hn
    apply (lower_bound_iff hn).mpr
    intro m hm hmn
    obtain ⟨p, hp, hl, hu⟩ := h (n * m) (Nat.mul_pos hn hm)
    have he : n * (m + 1) ∈ ends (n * m) := ⟨n, m, hm, hmn, le_rfl, rfl⟩
    exact ⟨p, hp, hl, hu.trans (Nat.sInf_le he)⟩

/-- A uniform short-interval hypothesis sufficient for the exact target. -/
theorem target_of_short_intervals
    (h : ∀ x : ℕ, 0 < x → ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ p ≤ x + Nat.sqrt x + 1) :
    target := by
  apply target_iff_threshold.mpr
  intro x hx
  obtain ⟨p, hp, hl, hu⟩ := h x hx
  rw [Nat.add_assoc] at hu
  exact ⟨p, hp, hl, hu.trans (threshold_bounds hx).1⟩

/-- Conversely the target gives a square-root interval with a fourth-root error. -/
theorem short_intervals_of_target (h : target) (x : ℕ) (hx : 0 < x) :
    let k := Nat.sqrt x + 1
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ p ≤ x + k + 3 * Nat.sqrt (2 * k) := by
  obtain ⟨p, hp, hl, hu⟩ := target_iff_threshold.mp h x hx
  exact ⟨p, hp, hl, hu.trans (threshold_bounds hx).2⟩

#print axioms threshold_mem
#print axioms threshold_bounds
#print axioms target_iff_threshold

/-- Transfer an explicit backward interval result to the first aligned rows.
The hypothesis is the integer formulation of a short-interval estimate. -/
theorem lower_bound_of_backward_intervals {b n T u v : ℕ}
    (hn : 0 < n) (hT : T ≤ n) (hb : b ^ u ≤ n ^ v)
    (h : ∀ x d : ℕ, T ≤ x → x ^ u ≤ d ^ (u + v) →
      ∃ p : ℕ, p.Prime ∧ x ≤ p + d ∧ p ≤ x) :
    b ≤ a n := by
  apply (lower_bound_iff hn).mpr
  intro m _ hmb
  have hpos : T ≤ n * (m + 1) := hT.trans (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have hpow : (n * (m + 1)) ^ u ≤ n ^ (u + v) := by
    rw [mul_pow, pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmb u).trans hb)
  obtain ⟨p, hp, hl, hu⟩ := h (n * (m + 1)) n hpos hpow
  rw [Nat.mul_add, Nat.mul_one] at hl
  exact ⟨p, hp, by omega, hu⟩

#print axioms lower_bound_of_backward_intervals
#print axioms target_of_short_intervals
#print axioms short_intervals_of_target
#print axioms square_window
#print axioms target_iff_H1
#print axioms oppermann_of_target

#print axioms bad_nonempty
#print axioms lower_bound_iff
#print axioms two_le_a
#print axioms subinterval
#print axioms rows_iff_band
#print axioms target_iff_band

end OeisA110835
