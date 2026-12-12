import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.ZMod.Basic
import OEIS.Record4
open scoped Pointwise NNRat
open Finset
namespace OeisA4290
variable {n : ℕ}

/-- Residue set of binary decimal strings of length at most t, scaled by c. -/
def S (c : ZMod n) : ℕ → Finset (ZMod n)
  | 0 => 0
  | t+1 => {0,c} + S (c * 10) t

lemma Szero (c : ZMod n) (t : ℕ) : 0 ∈ S c t := by
  induction t generalizing c with
  | zero => simp [S]
  | succ t ih =>
    rw [S]
    simpa using add_mem_add (show (0 : ZMod n) ∈ ({0,c} : Finset (ZMod n)) by simp) (ih (c*10))

lemma Ssplit (c : ZMod n) (i j : ℕ) :
    S c (i + j) = S c i + S (c * 10 ^ i) j := by
  induction i generalizing c with
  | zero => simp [S]
  | succ i ih =>
    rw [Nat.succ_add, S, ih, S, add_assoc]
    have he : c * 10 * 10 ^ i = c * 10 ^ (i+1) := by ring
    rw [he]

lemma Sdecimal (c : ZMod n) {k x : ℕ} (h : x < 10 ^ k) :
    c * x ∈ 9 • S c k := by
  induction k generalizing c x with
  | zero =>
    have hx : x = 0 := by simpa using h
    simpa [hx] using (zero_mem_nsmul (n := 9) (Szero c 0))
  | succ k ih =>
    have hu : ∀ i : ℕ, c * i ∈ i • ({0,c} : Finset (ZMod n)) := by
      intro i
      induction i with
      | zero => simp
      | succ i hi =>
        rw [Nat.cast_succ, mul_add, mul_one, succ_nsmul]
        exact add_mem_add hi (by simp)
    have hd : c * ↑(x % 10) ∈ 9 • ({0,c} : Finset (ZMod n)) :=
      nsmul_subset_nsmul (Subset.refl _) (by simp) (by omega) (hu (x%10))
    have hq := ih (c*10) (x := x / 10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rwa [← pow_succ]))
    have hx : c * x = c * ↑(x % 10) + c * 10 * ↑(x / 10) := by
      have := congrArg (fun t : ℕ => c * (t : ZMod n)) (Nat.mod_add_div x 10)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_assoc] using this.symm
    rw [hx, S, nsmul_add]
    exact add_mem_add hd hq

variable [NeZero n]

theorem nine_covers {k : ℕ} (hk : n ≤ 10 ^ k) {c : ZMod n} (hc : IsUnit c) :
    9 • S c k = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  have h := Sdecimal c (lt_of_lt_of_le (ZMod.val_lt (c⁻¹*x)) hk)
  rwa [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit c hc, one_mul] at h

theorem growth_step {k : ℕ} (hk : n ≤ 10 ^ k) (h10 : IsUnit (10 : ZMod n))
    {c : ZMod n} (hc : IsUnit c) (j : ℕ) :
    n * (#(S c j)) ^ 8 ≤ (#(S c (j + k))) ^ 9 := by
  have h := pluennecke_ruzsa_inequality_nsmul_add
    (show (S c j).Nonempty from ⟨_, Szero c j⟩) (S (c * 10 ^ j) k) 9
  rw [nine_covers hk (hc.mul (h10.pow j)), card_univ, ZMod.card, ← Ssplit] at h
  have hp := card_pos.mpr (show (S c j).Nonempty from ⟨_, Szero c j⟩)
  have hp' : (0 : ℚ≥0) < #(S c j) := by exact_mod_cast hp
  have goal' : (n : ℚ≥0) * (#(S c j) : ℚ≥0) ^ 8 ≤ (#(S c (j+k)) : ℚ≥0) ^ 9 := by
    field_simp at h
    exact h
  exact_mod_cast goal'


theorem growth_iter {k : ℕ} (hk : n ≤ 10 ^ k) (h10 : IsUnit (10 : ZMod n))
    {c : ZMod n} (hc : IsUnit c) (r : ℕ) :
    n ^ (9 ^ r) ≤ (#(S c (k*r))) ^ (9 ^ r) * n ^ (8 ^ r) := by
  induction r with
  | zero => simp [S]
  | succ r ih =>
    have hs := growth_step hk h10 hc (k * r)
    rw [Nat.mul_succ, pow_succ 9, pow_succ 8]
    calc
      n ^ (9 ^ r * 9) = (n ^ (9 ^ r)) ^ 8 * n ^ (9 ^ r) := by
        rw [pow_mul, pow_succ _ 8]
      _ ≤ ((#(S c (k*r))) ^ (9 ^ r) * n ^ (8 ^ r)) ^ 8 * n ^ (9 ^ r) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ih _)
      _ = (n * (#(S c (k*r))) ^ 8) ^ (9 ^ r) * n ^ (8 ^ r * 8) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (9 ^ r) 8]
        ring
      _ ≤ ((#(S c (k*r+k))) ^ 9) ^ (9 ^ r) * n ^ (8 ^ r * 8) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
      _ = _ := by rw [← pow_mul, Nat.mul_comm 9 (9 ^ r)]

lemma half {k r : ℕ} (hk : n ≤ 10 ^ k) (h10 : IsUnit (10 : ZMod n))
    {c : ZMod n} (hc : IsUnit c) (hr : n ^ (8 ^ r) < 2 ^ (9 ^ r)) :
    n < 2 * #(S c (k*r)) := by
  have hs := growth_iter hk h10 hc r
  have hp := card_pos.mpr (show (S c (k*r)).Nonempty from ⟨_, Szero c _⟩)
  by_contra! h
  have ht := Nat.pow_le_pow_left h (9 ^ r)
  rw [mul_pow, mul_comm] at ht
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos hp))) (ht.trans hs)

lemma large_sum {A B : Finset (ZMod n)} (ha : n < 2 * #A) (hb : n < 2 * #B)
    (z : ZMod n) : z ∈ A + B := by
  let C := B.image (fun b => z-b)
  have hc : #C = #B := card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have h := card_union_add_card_inter A C
  have hn := card_le_univ (A ∪ C)
  rw [ZMod.card] at hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(A ∩ C) by omega)
  obtain ⟨hxA,hxC⟩ := mem_inter.mp hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hxC
  exact mem_add.mpr ⟨x,hxA,y,hy,by rw [← he, sub_add_cancel]⟩

lemma prepend {x b t : ℕ} (hx : x < 10 ^ t) (hg : Good x) (hb : b = 0 ∨ b = 1) :
    b + 10*x < 10 ^ (t+1) ∧ Good (b + 10*x) := by
  refine ⟨by rw [pow_succ]; omega, ?_⟩
  by_cases hz : b = 0 ∧ x = 0
  · simp [hz.1,hz.2,Good]
  intro d hd
  rw [Nat.digits_add 10 (by decide) b x (by omega) (by omega)] at hd
  rcases List.mem_cons.mp hd with rfl | h
  · exact hb
  · exact hg d h

omit [NeZero n] in
lemma Srep {c z : ZMod n} {t : ℕ} (h : z ∈ S c t) :
    ∃ x : ℕ, x < 10 ^ t ∧ Good x ∧ c * x = z := by
  induction t generalizing c z with
  | zero =>
    simp [S] at h
    exact ⟨0,by simp,by simp [Good],by simp [h]⟩
  | succ t ih =>
    rw [S] at h
    obtain ⟨w,hw,y,hy,rfl⟩ := mem_add.mp h
    obtain ⟨x,hx,hg,rfl⟩ := ih hy
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · have h := prepend (b := 0) hx hg (Or.inl rfl)
      exact ⟨_, h.1,h.2,by push_cast; ring⟩
    · have h := prepend (b := 1) hx hg (Or.inr rfl)
      exact ⟨_, h.1,h.2,by push_cast; ring⟩

theorem coprime_witness {k r : ℕ} (hk : n ≤ 10 ^ k) (h10 : Nat.Coprime 10 n)
    (hr : n ^ (8 ^ r) < 2 ^ (9 ^ r)) :
    ∃ x : ℕ, x < 10 ^ (k*r + k*r + 1) ∧ 0 < x ∧ n ∣ x ∧ Good x := by
  have hu : IsUnit (10 : ZMod n) := by simpa using (ZMod.isUnit_iff_coprime 10 n).mpr h10
  have h : (-1 : ZMod n) ∈ S 10 (k*r + k*r) := by
    rw [Ssplit]
    exact large_sum (half hk hu hu hr) (half hk hu (hu.mul (hu.pow _)) hr) _
  obtain ⟨x,hx,hg,he⟩ := Srep h
  have hw := prepend (b := 1) hx hg (Or.inr rfl)
  refine ⟨_, hw.1, by omega, (ZMod.natCast_eq_zero_iff _ n).mp ?_, hw.2⟩
  push_cast
  rw [he, add_neg_cancel]


omit [NeZero n] in
lemma reduce_witness (k r u : ℕ) {m : ℕ} (hm : 0 < m) (hk : m ≤ 10 ^ k)
    (hu : m ≤ 2 ^ u) (hr : m ^ (8 ^ r) < 2 ^ (9 ^ r)) :
    ∃ x : ℕ, x < 10 ^ (k*r + k*r + 1 + u) ∧ 0 < x ∧ m ∣ x ∧ Good x := by
  induction u generalizing m with
  | zero =>
    have : m = 1 := by rw [pow_zero] at hu; omega
    subst m
    exact coprime_witness hk (by decide) hr
  | succ u ih =>
    by_cases h : Nat.Coprime 10 m
    · let _ : NeZero m := ⟨by omega⟩
      obtain ⟨x,hx,hp,hd,hg⟩ := coprime_witness hk h hr
      exact ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),hp,hd,hg⟩
    · let g := Nat.gcd 10 m
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left m (by decide)
      have hg1 : 1 < g := by
        have : g ≠ 1 := h
        omega
      obtain ⟨q,hq⟩ := (show g ∣ m from Nat.gcd_dvd_right _ _)
      have hq0 : 0 < q := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hq
        omega
      have hq2 : 2 * q ≤ m := by rw [hq]; exact Nat.mul_le_mul_right q hg1
      have hqm : q ≤ m := by omega
      rw [pow_succ] at hu
      obtain ⟨x,hx,hp,hd,hg⟩ := ih hq0 (hqm.trans hk) (by omega)
        ((Nat.pow_le_pow_left hqm _).trans_lt hr)
      have hd' : m ∣ 10 * x := by
        rw [hq]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hd
      have hpre := prepend (b := 0) hx hg (Or.inl rfl)
      rw [zero_add] at hpre
      exact ⟨10*x,hpre.1,by omega,hd',hpre.2⟩

omit [NeZero n] in
/-- Each positive input up to 10^k has a binary decimal multiple of
length at most 12*k*t + 4*k + 1 whenever 4*k < 2^t. -/
theorem logarithmic_blocks {k t m : ℕ} (hm : 0 < m) (hk : m ≤ 10 ^ k) (ht : 4*k < 2^t) :
    a m < 10 ^ (12*k*t + 4*k + 1) := by
  have hm2 : m ≤ 2 ^ (4*k) := by
    rw [pow_mul]
    exact hk.trans (Nat.pow_le_pow_left (by decide) k)
  have he : 4*k * 8 ^ (6*t) < 9 ^ (6*t) := by
    calc
      _ < 2 ^ t * 8 ^ (6*t) := Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos (by decide))
      _ ≤ _ := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  have hr : m ^ (8 ^ (6*t)) < 2 ^ (9 ^ (6*t)) := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hm2 _)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) he
  obtain ⟨x,hx,hp,hd,hg⟩ := reduce_witness k (6*t) (4*k) hm hk hm2 hr
  rw [show 12*k*t + 4*k + 1 = k*(6*t) + k*(6*t) + 1 + 4*k by ring]
  apply lt_of_le_of_lt _ hx
  exact Nat.sInf_le (s := { y : ℕ | 0 < y ∧ m ∣ y ∧ ∀ d ∈ Nat.digits 10 y, d = 0 ∨ d = 1 })
    ⟨hp,hd,hg⟩

#print axioms growth_step
#print axioms growth_iter
#print axioms logarithmic_blocks

/-- A uniform family of strict comparisons with the benchmark. -/
theorem strict_record_prefix {j t k : ℕ} (ht : 4*j < 2^t) (hl : 12*j*t + 4*j + 1 < 9*k) :
    ∀ m ≤ 10 ^ j, a m < a (10 ^ k - 1) := by
  intro m hm
  rw [benchmark]
  have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hl
  rw [pow_succ, ← rep_eq (9*k)] at hp
  have hupper : a m < 10 ^ (12*j*t + 4*j + 1) := by
    by_cases hz : m = 0
    · rw [hz, a_zero]
      exact Nat.pow_pos (by decide)
    exact logarithmic_blocks (by omega) hm ht
  omega

#print axioms strict_record_prefix
end OeisA4290
