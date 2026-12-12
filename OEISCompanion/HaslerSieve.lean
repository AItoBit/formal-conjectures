import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# A sieve for a special case of Hasler's conjecture

For an odd prime $p$ and $m > 0$, put $k = 4p^m$.
The weaker condition $k-1 \mid 2^k-1$ forces $k=36$.
Since $36^4-1$ does not divide $2^{36}-1$, this rules out the entire
family for the original problem [A001146](https://oeis.org/A001146).

This development does not assume any of the conjectures in Formal Conjectures.
The argument uses the orders of 2 modulo prime powers via Euler's theorem.
-/

namespace OeisA1146

/-- Select the prime-power factors whose underlying primes are not 1 modulo
$p^{j+1}$. Euler's theorem bounds the $p$-part of their respective orders. -/
theorem sieve {p b m n : ℕ} (hp : p.Prime) (j : ℕ) (hp' : p.Coprime n)
    (h₂ : Nat.Coprime 2 n) (h : n ∣ 2 ^ (b * p ^ m) - 1) :
    ∃ d, d ∣ n ∧ d ∣ 2 ^ (b * p ^ j) - 1 ∧ n ≡ d [MOD p ^ (j + 1)] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at h₂
  | one => exact ⟨1, dvd_rfl, one_dvd _, .refl _⟩
  | coprime a c _ _ hac iha ihc =>
    have ha := dvd_mul_right a c
    have hc := dvd_mul_left c a
    obtain ⟨u, hu, hu', hau⟩ := iha (hp'.of_dvd_right ha) (h₂.of_dvd_right ha) (ha.trans h)
    obtain ⟨v, hv, hv', hcv⟩ := ihc (hp'.of_dvd_right hc) (h₂.of_dvd_right hc) (hc.trans h)
    exact ⟨u * v, mul_dvd_mul hu hv,
      ((hac.of_dvd_left hu).of_dvd_right hv).mul_dvd_of_dvd_of_dvd hu' hv', hau.mul hcv⟩
  | prime_pow q e hq he =>
    by_cases hq1 : p ^ (j + 1) ∣ q - 1
    · have hm := ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hq1).symm.pow e
      exact ⟨1, one_dvd _, one_dvd _, by simpa using hm⟩
    refine ⟨q ^ e, dvd_rfl, ?_, .refl _⟩
    have hφ := (Nat.modEq_iff_dvd' (Nat.one_le_pow' _ 1)).mp
      (Nat.ModEq.pow_totient h₂).symm
    have hg := Nat.dvd_gcd h hφ
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
    refine hg.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ?_)
    obtain ⟨u, v, hu, hv, hdecomp⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (Nat.gcd_dvd_left (b * p ^ m) (q ^ e).totient)
    obtain ⟨t, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
    rw [hdecomp]
    refine mul_dvd_mul hu (pow_dvd_pow _ ?_)
    by_contra! hj
    have hq' := Nat.gcd_dvd_right (b * p ^ m) (q ^ e).totient
    rw [hdecomp, Nat.totient_prime_pow hq he] at hq'
    have hpc := hp'.of_dvd_right (dvd_pow_self q he.ne')
    exact hq1 ((hpc.pow (j + 1) (e - 1)).dvd_of_dvd_mul_left
      (((pow_dvd_pow p hj).trans (dvd_mul_left _ u)).trans hq'))

/-- A necessary congruence for $k-1$ in the case $k=4p^m$. -/
theorem pred_sieve {k p m : ℕ} (hp : p.Prime) (hk : k = 4 * p ^ m)
    (h : k - 1 ∣ 2 ^ k - 1) (j : ℕ) (hj : j < m) :
    ∃ d, d ∣ k - 1 ∧ d ∣ 2 ^ (4 * p ^ j) - 1 ∧ p ^ (j + 1) ∣ d + 1 := by
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.succ_le_of_lt (mul_pos (by decide) (pow_pos hp.pos _))
  have hk' : k.Coprime (k - 1) := (Nat.coprime_self_sub_right hk1).mpr (Nat.coprime_one_right _)
  have hpk : p ^ (j + 1) ∣ k := by rw [hk]; exact (pow_dvd_pow p hj).trans (dvd_mul_left _ _)
  have hpc := hk'.of_dvd_left ((dvd_pow_self p (Nat.succ_ne_zero j)).trans hpk)
  have h2k : 2 ∣ k := by
    rw [hk]
    exact (by decide : 2 ∣ 4).trans (dvd_mul_right _ _)
  have hc := hk'.of_dvd_left h2k
  obtain ⟨d, hd, hd', he⟩ := sieve (b := 4) (m := m) hp j hpc hc (by rwa [← hk])
  exact ⟨d, hd, hd', ((he.add_right 1).dvd_iff dvd_rfl).mp (by rwa [Nat.sub_add_cancel hk1])⟩

/-- At $j=0$ the selected divisor divides 15. Of its four possible values
only $5$ gives an odd prime factor of $d+1$, namely $3$. -/
lemma force_three {k p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hk : k = 4 * p ^ m) (h : k - 1 ∣ 2 ^ k - 1) : p = 3 := by
  obtain ⟨d, _, hd, hpd⟩ := pred_sieve hp hk h 0 hm
  rw [pow_one] at hpd
  norm_num at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 15) hd
  have hp' : p ≤ 16 := (Nat.le_of_dvd (by omega : 0 < d + 1) hpd).trans (by omega)
  have hd' : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by interval_cases d <;> norm_num at *
  interval_cases p <;> norm_num at hp <;> omega

/-- At $j=2$ the seven primes other than 3 in $2^{36}-1$ occur to exponent 1.
Check the 128 possible products. -/
private theorem admissible_divisors {d : ℕ} (hd : d ∣ 2 ^ 36 - 1)
    (h27 : 27 ∣ d + 1) : 1295 ∣ d ∨ 665 ∣ d := by
  have h3 : Nat.Coprime d 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd' : d ∣ 5 * (7 * (13 * (19 * (37 * (73 * 109))))) :=
    (h3.pow_right 3).dvd_of_dvd_mul_left hd
  obtain ⟨a, r0, ha, hr0, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
  obtain ⟨b, r1, hb, hr1, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr0
  obtain ⟨c, r2, hc, hr2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr1
  obtain ⟨d, r3, hd19, hr3, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr2
  obtain ⟨e, r4, he, hr4, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr3
  obtain ⟨f, g, hf, hr5, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr4
  have mem {x p : ℕ} (hp : Nat.Prime p) (hx : x ∣ p) : x ∈ [1, p] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using (Nat.dvd_prime hp).mp hx
  have hcheck : ∀ a ∈ [1, 5], ∀ b ∈ [1, 7], ∀ c ∈ [1, 13], ∀ d ∈ [1, 19],
      ∀ e ∈ [1, 37], ∀ f ∈ [1, 73], ∀ g ∈ [1, 109],
      let z := a * (b * (c * (d * (e * (f * g)))))
      27 ∣ z + 1 → 1295 ∣ z ∨ 665 ∣ z := by decide +kernel
  exact hcheck a (mem (by norm_num) ha) b (mem (by norm_num) hb) c (mem (by norm_num) hc)
    d (mem (by norm_num) hd19) e (mem (by norm_num) he) f (mem (by norm_num) hf)
    g (mem (by norm_num) hr5) h27

/-- The only positive exponent for which $4p^m-1$ divides $2^{4p^m}-1$,
for an odd prime $p$, is $m=2$ with $p=3$. -/
theorem force_36 {k p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hk : k = 4 * p ^ m) (h : k - 1 ∣ 2 ^ k - 1) : k = 36 := by
  have hp3 := force_three hp hp2 hm hk h
  subst p
  by_cases hm3 : m < 3
  · interval_cases m
    · subst k
      exact False.elim ((by decide : ¬(4 * 3 ^ 1 - 1 ∣ 2 ^ (4 * 3 ^ 1) - 1 : Prop)) h)
    · exact hk
  obtain ⟨d, hd, h36, h27⟩ := pred_sieve hp hk h 2 (by omega)
  -- The powers of 3 repeat after 36 steps modulo lcm(1295, 665) = 24605.
  have hres : ∀ i : Fin 36, ¬ 1 ≡ 4 * 3 ^ i.val [MOD 1295] ∧
      ¬ 1 ≡ 4 * 3 ^ i.val [MOD 665] := by
    rintro ⟨i, hi⟩
    dsimp only
    interval_cases i <;> decide
  let i : Fin 36 := ⟨m % 36, Nat.mod_lt _ (by decide)⟩
  have hz : k ≡ 4 * 3 ^ i.val [MOD 24605] := by
    have hpw := (by decide : 3 ^ 36 ≡ 1 [MOD 24605]).pow (m / 36)
    rw [one_pow, ← pow_mul] at hpw
    have h' := (hpw.mul_left (3 ^ i.val)).mul_left 4
    rw [mul_one, ← pow_add, show i.val + 36 * (m / 36) = m from Nat.mod_add_div m 36] at h'
    rwa [hk]
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.succ_le_of_lt (by positivity)
  rcases admissible_divisors h36 h27 with hs | hs
  · exact False.elim ((hres i).1 (((Nat.modEq_iff_dvd' hk1).mpr (hs.trans hd)).trans
      (hz.of_dvd (by decide))))
  · exact False.elim ((hres i).2 (((Nat.modEq_iff_dvd' hk1).mpr (hs.trans hd)).trans
      (hz.of_dvd (by decide))))

/-- This family has no solutions to the full divisibility condition. -/
theorem not_four_mul_odd_prime_pow {k p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hk : k = 4 * p ^ m) : ¬(k ^ 4 - 1 ∣ 2 ^ k - 1) := by
  intro h
  have hk36 := force_36 hp hp2 hm hk ((Nat.sub_one_dvd_pow_sub_one k 4).trans h)
  rw [hk36] at h
  exact (by decide : ¬(36 ^ 4 - 1 ∣ 2 ^ 36 - 1 : Prop)) h

#print axioms sieve
#print axioms pred_sieve
#print axioms force_three
#print axioms admissible_divisors
#print axioms force_36
#print axioms not_four_mul_odd_prime_pow
end OeisA1146
