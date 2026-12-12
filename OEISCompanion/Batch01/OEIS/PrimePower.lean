import OEIS.A087207
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Correcting the prime-visit formulation in the comment of OEIS A087207.
A prime power is permitted to have exponent one. -/

namespace OeisA87207

theorem prime_power_image {n : ℕ} (h : IsPrimePow n) : ∃ e : ℕ, a n = 2 ^ e := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (isPrimePow_iff_card_primeFactors_eq_one.mp h)
  exact ⟨Nat.primeCounting p - 1, by rw [a, Nat.support_factorization, hp, Finset.sum_singleton]⟩

theorem three_steps {n : ℕ} (h : IsPrimePow n) : (a^[3]) n = 0 := by
  obtain ⟨e,he⟩ := prime_power_image h
  change a (a (a n)) = 0
  rw [he]
  cases e with
  | zero => decide +kernel
  | succ j =>
    have hi : a (2 ^ (j + 1)) = a 2 := by simpa using collapse_two j 1
    rw [hi]
    decide +kernel

theorem non_power_stays_large {n : ℕ} (hn : 2 ≤ n) (h : ¬ IsPrimePow n) : 2 ≤ a n := by
  have hc := Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp h)
  rw [a, Nat.support_factorization]
  calc
    2 ≤ n.primeFactors.card := hc
    _ = ∑ _ ∈ n.primeFactors, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun p _ => Nat.one_le_pow _ _ (by decide)

private theorem visit {k n : ℕ} (hn : 2 ≤ n) (hk : (a^[k]) n = 0) :
    ∃ t, IsPrimePow ((a^[t]) n) := by
  induction k generalizing n with
  | zero =>
    change n = 0 at hk
    omega
  | succ k ih =>
    by_cases h : IsPrimePow n
    · exact ⟨0,h⟩
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨t,ht⟩ := ih (non_power_stays_large hn h) hk
    exact ⟨t+1, by rw [Function.iterate_succ_apply]; exact ht⟩

/-- Exact pointwise equivalence, and hence the corrected universal statement. -/
theorem hits_zero_iff_prime_power (n : ℕ) (hn : 2 ≤ n) :
    (∃ k : ℕ, (a^[k]) n = 0) ↔ ∃ t : ℕ, IsPrimePow ((a^[t]) n) := by
  constructor
  · rintro ⟨k,hk⟩
    exact visit hn hk
  · rintro ⟨t,ht⟩
    exact ⟨3+t, by rw [Function.iterate_add_apply]; exact three_steps ht⟩

theorem target_iff_prime_power :
    target ↔ ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, IsPrimePow ((a^[t]) n) := by
  refine ⟨fun h n hn => (hits_zero_iff_prime_power n hn).mp (h n), ?_⟩
  intro h n
  by_cases hn : 2 ≤ n
  · exact (hits_zero_iff_prime_power n hn).mpr (h n hn)
  exact ⟨1, by interval_cases n <;> decide +kernel⟩

/-- An entire two-parameter family of orbits refutes the prime-visit claim. -/
theorem no_prime_visit {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (he : 2 ≤ e) :
    (∀ j : ℕ, 2 ^ j ≠ p ^ e) ∧ (∀ t : ℕ, ¬ Nat.Prime ((a^[t]) (p ^ e))) ∧
    (a^[3]) (p ^ e) = 0 := by
  have hpow : IsPrimePow (p ^ e) := ⟨p,e,hp.prime,by omega,rfl⟩
  have h3 := three_steps hpow
  have hpc : 3 ≤ Nat.primeCounting p :=
    le_trans (by decide +kernel : 3 ≤ Nat.primeCounting 5) (Nat.monotone_primeCounting h5)
  have ha : a (p ^ e) = 2 ^ (Nat.primeCounting p - 1) := by
    rw [a, Nat.support_factorization, Nat.primeFactors_prime_pow (by omega) hp,
      Finset.sum_singleton]
  refine ⟨?_, ?_, h3⟩
  · intro j hj
    have hd : p ∣ 2 ^ j := hj.symm ▸ dvd_pow_self p (show e ≠ 0 by omega)
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
    omega
  · intro t
    by_cases h : t < 3
    · interval_cases t
      · exact Nat.Prime.not_prime_pow he
      · change ¬ Nat.Prime (a (p^e))
        rw [ha]
        exact Nat.Prime.not_prime_pow (by omega)
      · change ¬ Nat.Prime (a (a (p^e)))
        rw [ha]
        obtain ⟨j, hj⟩ : ∃ j, Nat.primeCounting p - 1 = j+1 :=
          ⟨Nat.primeCounting p - 2, by omega⟩
        have hi : a (2 ^ (j + 1)) = a 2 := by simpa using collapse_two j 1
        rw [hj, hi]
        decide +kernel
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Nat.add_comm, Function.iterate_add_apply, h3,
      Function.iterate_fixed (by decide +kernel : a 0 = 0)]
    decide

#print axioms hits_zero_iff_prime_power
#print axioms target_iff_prime_power
#print axioms no_prime_visit

end OeisA87207
