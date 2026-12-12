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

module

public import FormalConjecturesUtil

/-!
# OEIS proof companion

This file checks the auxiliary results without importing any of the ten conjecture files.
Each unresolved question is recorded as a proposition. No result below assumes one.
Run it from a Formal Conjectures checkout as described in README.md.
-/
@[expose] public section

/- ## [A000002](https://oeis.org/A000002) -/

namespace OeisA2

/--
`wordPrefix n` is the finite Kolakoski word after expanding `n` runs beyond the seed `[1, 2, 2]`.
At stage $n$, position $n+2$ supplies the next run length, and the emitted symbol is $1$ for
even $n$ and $2$ for odd $n$.
-/
def wordPrefix : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | n + 1 =>
      let xs := wordPrefix n
      let runLength := if xs.getD (n + 2) 1 = 2 then 2 else 1
      let nextSymbol := if n % 2 = 0 then 1 else 2
      xs ++ List.replicate runLength nextSymbol

/-- Every generated prefix is long enough for the next unread run length. -/
theorem prefix_length (n : ℕ) : n + 3 ≤ (wordPrefix n).length := by
  induction n with
  | zero => norm_num [wordPrefix]
  | succ n ih =>
      simp only [wordPrefix, List.length_append, List.length_replicate]
      split <;> omega

/-- The read cursor used to generate the next run is always inside the generated prefix. -/
theorem cursor_lt_prefix_length (n : ℕ) : n + 2 < (wordPrefix n).length := by
  have h := prefix_length n
  omega

/-- Every symbol in every generated prefix is either `1` or `2`. -/
theorem prefix_mem_one_or_two (n : ℕ) : ∀ x ∈ wordPrefix n, x = 1 ∨ x = 2 := by
  induction n with
  | zero => simp [wordPrefix]
  | succ n ih =>
      intro x hx
      simp only [wordPrefix, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ih x hx
      · rw [List.eq_of_mem_replicate hx]
        by_cases h : n % 2 = 0 <;> simp [h]

/-- The Kolakoski sequence, using its official one-based indexing and extended by `a 0 = 0`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => (wordPrefix n).getD n 0

/-- Every positive-index term of the public sequence is one or two. -/
theorem a_one_or_two {n : ℕ} (hn : 0 < n) : a n = 1 ∨ a n = 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlt : n < (wordPrefix n).length := by
    have h := prefix_length n
    omega
  apply prefix_mem_one_or_two n
  rw [a]
  have hget : (wordPrefix n).getD n 0 = (wordPrefix n)[n] :=
    List.getD_eq_getElem (l := wordPrefix n) (d := 0) hlt
  rw [hget]
  exact List.getElem_mem hlt

theorem a_0 : a 0 = 0 := by rfl

theorem a_1 : a 1 = 1 := by norm_num [a, wordPrefix]

theorem a_2 : a 2 = 2 := by norm_num [a, wordPrefix]

theorem a_3 : a 3 = 2 := by norm_num [a, wordPrefix]

theorem a_4 : a 4 = 1 := by norm_num [a, wordPrefix]

theorem a_5 : a 5 = 1 := by norm_num [a, wordPrefix]

theorem a_6 : a 6 = 2 := by norm_num [a, wordPrefix]

theorem a_7 : a 7 = 1 := by norm_num [a, wordPrefix]

theorem a_8 : a 8 = 2 := by norm_num [a, wordPrefix]

theorem a_9 : a 9 = 2 := by norm_num [a, wordPrefix]

theorem a_10 : a 10 = 1 := by norm_num [a, wordPrefix]

/-- The next run length read from the prefix agrees with the public sequence. -/
theorem cursor_eq_a (n : ℕ) : (wordPrefix n).getD (n + 2) 1 = a (n + 3) := by
  have step (m i d : ℕ) (hi : i < (wordPrefix m).length) :
      (wordPrefix (m + 1)).getD i d = (wordPrefix m).getD i d := by
    rw [wordPrefix, List.getD_append _ _ _ _ hi]
  have h := cursor_lt_prefix_length n
  rw [a, step (n + 1) _ _ (by have := prefix_length (n + 1); omega), step n _ _ h,
    List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

/-- After $n+2$ runs the length is twice the number of runs minus the number of ones
among their lengths. The extra index $0$ contributes nothing since $a(0)=0$. -/
theorem prefix_length_add_count (n : ℕ) :
    (wordPrefix n).length + ((Finset.range (n + 3)).filter (fun i ↦ a i = 1)).card =
      2 * (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [wordPrefix, List.length_append, List.length_replicate, cursor_eq_a,
      show n + 1 + 3 = n + 3 + 1 by omega, Finset.range_add_one, Finset.filter_insert]
    rcases a_one_or_two (show 0 < n + 3 by omega) with h | h <;>
      simp [h] <;> omega

open Filter Topology

/-- The density question is equivalent to a limit for the lengths of the constructed
prefixes. The shifts account for the two seed runs and the extra index $0$. -/
theorem density_one_iff_prefix_growth :
    {i : ℕ | a i = 1}.HasDensity (1 / 2 : ℝ) ↔
      Tendsto (fun n : ℕ ↦ ((wordPrefix n).length + 2 : ℝ) / (n + 3 : ℝ))
        atTop (𝓝 (3 / 2)) := by
  let S := {i : ℕ | a i = 1}
  have hid (n : ℕ) : S.partialDensity Set.univ (n + 3) =
      2 - ((wordPrefix n).length + 2 : ℝ) / (n + 3 : ℝ) := by
    have h : S ∩ Set.Iio (n + 3) =
        ↑((Finset.range (n + 3)).filter (fun i ↦ a i = 1)) := by
      ext i
      simp [S, and_comm]
    rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, h, Set.ncard_coe_finset,
      ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    linarith [show ((wordPrefix n).length : ℝ) +
      ((Finset.range (n + 3)).filter (fun i ↦ a i = 1)).card = 2 * (n + 2 : ℝ) by
        exact_mod_cast prefix_length_add_count n]
  rw [Set.HasDensity, ← tendsto_add_atTop_iff_nat 3]
  change Tendsto (fun n : ℕ ↦ S.partialDensity Set.univ (n + 3)) _ _ ↔ _
  simp_rw [hid]
  constructor <;> intro h <;>
    convert (tendsto_const_nhds (x := (2 : ℝ))).sub h using 1 <;> norm_num

/--
"It is an unsolved problem to show that the density of 1's is equal to 1/2."
— [A000002](https://oeis.org/A000002)
-/
def density_one : Prop :=
  {n : ℕ | a n = 1}.HasDensity (1 / 2 : ℝ)

end OeisA2

/- ## [A000040](https://oeis.org/A000040) -/

namespace OeisA40

/-- The sequence of prime numbers, with $a(0) = 0$ and $a(n) = p_n$ for $n \ge 1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => Nat.nth Nat.Prime n'

/-- Value of the sequence `a` at 0. -/
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
theorem a_1 : a 1 = 2 := by
  change Nat.nth Nat.Prime 0 = 2
  exact Nat.nth_prime_zero_eq_two

/-- Value of the sequence `a` at 2. -/
theorem a_2 : a 2 = 3 := by
  change Nat.nth Nat.Prime 1 = 3
  exact Nat.nth_prime_one_eq_three

/-- Value of the sequence `a` at 3. -/
theorem a_3 : a 3 = 5 := by
  change Nat.nth Nat.Prime 2 = 5
  exact Nat.nth_prime_two_eq_five

/-- Value of the sequence `a` at 4. -/
theorem a_4 : a 4 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  exact Nat.nth_prime_three_eq_seven

open Real in
/-- Ordowski's inequality holds at arbitrarily large indices. Otherwise $\log p_n$ grows at
least linearly, contradicting the divergence of the sum of the reciprocals of the primes. -/
theorem exists_gt_log_log_sub_lt (N : ℕ) :
    ∃ n > N, log (log (a (n + 1) : ℝ)) - log (log (a n : ℝ)) < 1 / (n : ℝ) := by
  by_contra! h
  have hp (n : ℕ) (hn : 0 < n) : 1 < (a n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact_mod_cast (Nat.prime_nth_prime m).one_lt
  let c := log (a (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hc : 0 < c := div_pos (log_pos (hp (N + 1) (by omega))) (by positivity)
  have bound (n : ℕ) (hn : N + 1 ≤ n) : (n : ℝ) * c ≤ log (a n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_of_eq (mul_div_cancel₀ _ (by positivity))
    | succ n hn ih =>
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hs := h n hn
      rw [le_sub_iff_add_le, ← exp_le_exp, exp_add,
        exp_log (log_pos (hp n (by omega))), exp_log (log_pos (hp (n + 1) (by omega)))] at hs
      rw [Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ hs
      calc
        _ = (1 / (n : ℝ) + 1) * (n * c) := by field_simp; rw [add_comm]
        _ ≤ _ := mul_le_mul (add_one_le_exp _) ih (by positivity) (exp_pos _).le
  have hs : Summable fun n : ℕ ↦ (1 : ℝ) / a n := by
    refine (summable_geometric_of_lt_one (exp_pos (-c)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).of_norm_bounded_eventually_nat ?_
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
    rw [Real.norm_of_nonneg (by positivity), one_div, ← exp_nat_mul, mul_neg, exp_neg]
    exact inv_anti₀ (exp_pos _)
      ((le_log_iff_exp_le (zero_lt_one.trans (hp n (by omega)))).mp (bound n hn))
  apply Nat.Primes.not_summable_one_div
  have hi : Function.Injective (fun p : Nat.Primes ↦ Nat.count Nat.Prime p + 1) :=
    fun p q h ↦ Subtype.ext (Nat.count_injective p.prop q.prop (Nat.succ.inj h))
  exact (hs.comp_injective hi).congr (fun p ↦ by simp [a, Nat.nth_count p.prop])

/--
**Conjecture from Thomas Ordowski (2023)**:
$\log \log a(n+1) - \log \log a(n) < 1/n$ for $n > 0$.
-/
def conjecture : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.log (Real.log (a (n + 1) : ℝ)) - Real.log (Real.log (a n : ℝ)) < 1 / (n : ℝ)

end OeisA40

/- ## [A000041](https://oeis.org/A000041) -/

namespace OeisA41

open Nat Finset

/-- Enumerate partitions of $n$ with at most $l$ parts by adjoining a positive first part.
The finite set removes repeated choices of the same multiset. -/
def parts : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, n => if n = 0 then {0} else ∅
  | l + 1, n => if n = 0 then {0} else
      (range n).biUnion fun i ↦ (parts l i).image fun s ↦ (n - i) ::ₘ s

/-- Forgetting the proof fields identifies partitions with the enumerated multisets. -/
theorem card_parts (k : ℕ) : partitionNumber k = (parts k k).card := by
  have zero (s : Multiset ℕ) : s = 0 ↔ (∀ i ∈ s, 0 < i) ∧ s.sum = 0 := by
    refine ⟨by rintro rfl; simp, ?_⟩
    rintro ⟨h, hsum⟩
    exact Partition.partition_zero_parts ⟨s, fun {_} hi ↦ h _ hi, hsum⟩
  have mem (l n : ℕ) (hn : n ≤ l) (s : Multiset ℕ) :
      s ∈ parts l n ↔ (∀ i ∈ s, 0 < i) ∧ s.sum = n := by
    induction l generalizing n s with
    | zero =>
      rw [show n = 0 by omega, parts, if_pos rfl, mem_singleton, zero s]
    | succ l ih =>
      rw [parts]
      split
      · subst n
        rw [mem_singleton, zero s]
      · simp only [mem_biUnion, mem_range, mem_image]
        constructor
        · rintro ⟨i, hi, t, ht, rfl⟩
          obtain ⟨h₁, h₂⟩ := (ih i (by omega) t).mp ht
          simpa [h₂, Nat.sub_add_cancel hi.le, hi] using h₁
        · rintro ⟨h₁, h₂⟩
          induction s using Multiset.induction_on with
          | empty => simp at h₂; omega
          | cons a t _ =>
            rw [Multiset.sum_cons] at h₂
            have ha := h₁ a (by simp)
            exact ⟨t.sum, by omega, t, (ih t.sum (by omega) t).mpr
              ⟨fun i hi ↦ h₁ i (Multiset.mem_cons_of_mem hi), rfl⟩,
              by rw [show n - t.sum = a by omega]⟩
  rw [partitionNumber, Fintype.card]
  apply Finset.card_bij (fun (p : Partition k) _ ↦ p.parts)
  · exact fun p _ ↦ (mem k k le_rfl _).mpr ⟨fun _ hi ↦ p.parts_pos hi, p.parts_sum⟩
  · exact fun p _ q _ h ↦ Nat.Partition.ext h
  · intro s hs
    obtain ⟨hp, hsum⟩ := (mem k k le_rfl s).mp hs
    exact ⟨⟨s, fun {_} hi ↦ hp _ hi, hsum⟩, mem_univ _, rfl⟩

theorem partitionNumber_3 : partitionNumber 3 = 3 := by
  rw [card_parts]
  decide +kernel

theorem partitionNumber_4 : partitionNumber 4 = 5 := by
  rw [card_parts]
  decide +kernel

theorem partitionNumber_5 : partitionNumber 5 = 7 := by
  rw [card_parts]
  decide +kernel

/-- At index $k$ it suffices to rule out prime exponents below $k$. Forgetting the
order of a composition gives the bound $p(k) \le 2^{k-1}$. -/
theorem no_power_iff_prime_exponents (k : ℕ) :
    ¬ IsPerfectPower (partitionNumber k) ↔
      ∀ x p : ℕ, 1 < x → p.Prime → p < k → x ^ p ≠ partitionNumber k := by
  constructor
  · exact fun h x p hx hp _ he ↦ h ⟨x, p, hx, hp.one_lt, he⟩
  · rintro h ⟨x, m, hx, hm, he⟩
    have hb : 2 ^ m ≤ (2 : ℕ) ^ (k - 1) := by
      rw [← composition_card]
      refine (Nat.pow_le_pow_left hx m).trans ?_
      rw [he]
      exact Fintype.card_le_of_surjective _ Partition.ofComposition_surj
    have hm' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hb
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp' := Nat.le_of_dvd (by omega : 0 < m) hd
    obtain ⟨q, rfl⟩ := hd
    apply h (x ^ q) p (Nat.one_lt_pow (by rintro rfl; simp at hm) hx) hp (by omega)
    rwa [← pow_mul, mul_comm q]

/-- Sun's assertion for the first six partition numbers. -/
theorem no_power_of_le_five (k : ℕ) (hk : k ≤ 5) : ¬ IsPerfectPower (partitionNumber k) := by
  interval_cases k <;>
    simp only [partitionNumber_zero, partitionNumber_one, partitionNumber_two,
      partitionNumber_3, partitionNumber_4, partitionNumber_5] <;> decide +kernel

/--
There are no partition numbers $a(k)$ of the form $x^m$, with $x,m$ integers $>1$.
See comment by Zhi-Wei Sun (Dec 02 2013).
-/
def noPowerPartitionNumber : Prop :=
  ∀ k, ¬IsPerfectPower (partitionNumber k)

end OeisA41

/- ## [A000224](https://oeis.org/A000224) -/

namespace OeisA224

/-- The number of squares modulo $n$ for $n>0$, extended by $a(0)=1$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- Value of the sequence `a` at 0. -/
theorem a_0 : a 0 = 1 := by decide

/-- Value of the sequence `a` at 1. -/
theorem a_1 : a 1 = 1 := by decide

/-- Value of the sequence `a` at 2. -/
theorem a_2 : a 2 = 2 := by decide

/-- Value of the sequence `a` at 3. -/
theorem a_3 : a 3 = 2 := by decide

/-- Value of the sequence `a` at 4. -/
theorem a_4 : a 4 = 2 := by decide

/-- The residues of $k$ and $n-k$ have the same square. -/
theorem a_eq_card_image {n : ℕ} (hn : 0 < n) :
    a n = ((Finset.range (n / 2 + 1)).image (fun k : ℕ ↦ k ^ 2 % n)).card := by
  rw [a, if_neg hn.ne']
  congr 1
  apply Finset.Subset.antisymm _ (Finset.image_subset_image (Finset.range_mono (by omega)))
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hk
  by_cases h : k ≤ n / 2
  · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · refine Finset.mem_image.mpr ⟨n - k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_sub hk.le, ZMod.natCast_self,
      zero_sub, neg_sq, Nat.cast_pow]

/-- If $n = (2i+1)(2j+1)$ is odd and composite, then $j-i$ and $i+j+1$ give the same
square modulo $n$ even among representatives in the first half of the interval. -/
theorem a_le_half_of_not_prime {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    a n ≤ n / 2 := by
  obtain ⟨u, v, hu, huv, h⟩ : ∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u * v = n :=
    ⟨n.minFac, n / n.minFac, (Nat.minFac_prime (by omega)).two_le,
      Nat.minFac_le_div (by omega) hc, Nat.mul_div_cancel' (Nat.minFac_dvd n)⟩
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := Nat.odd_mul.mp (show Odd (u * v) by rwa [h])
  have hij : i ≤ j := by omega
  have hsum : i + j + 1 ≤ n / 2 := by
    have hpos : 0 < i * j := Nat.mul_pos (by omega) (by omega)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith
  have hsq : (i + j + 1) ^ 2 = (j - i) ^ 2 + n := by
    zify [hij] at h ⊢
    nlinarith
  rw [a_eq_card_image (by omega)]
  apply Nat.le_of_lt_succ
  rw [← Finset.card_range (n / 2).succ]
  apply lt_of_le_of_ne Finset.card_image_le
  intro hcard
  have hinj := Finset.injOn_of_card_image_eq hcard
  have heq : i + j + 1 = j - i := hinj
    (Finset.mem_range.mpr (by omega : i + j + 1 < n / 2 + 1))
    (Finset.mem_range.mpr (by omega : j - i < n / 2 + 1))
    (by dsimp; rw [hsq, Nat.add_mod_right])
  omega

/-- For an odd composite satisfying the congruence, the quotient would exceed four. -/
theorem exists_quotient_gt_four {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime)
    (h : n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) :
    ∃ q > 4, n ^ 2 = 1 + a n * (a n - 1) * q := by
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow 2 n (by omega))).mp h.symm
  refine ⟨q, ?_, hq⟩
  by_contra! hle
  have ha := a_le_half_of_not_prime hn ho hc
  have hh : 2 * a n + 1 ≤ n := by have := Nat.odd_iff.mp ho; omega
  have hbound := Nat.mul_le_mul (Nat.mul_le_mul_left (a n) (Nat.sub_le (a n) 1)) hle
  by_cases hz : a n = 0
  · simp [hz] at hq
    nlinarith
  nlinarith [Nat.pow_le_pow_left hh 2]

/--
$n^2 \equiv 1 \pmod{a(n)(a(n)-1)}$ if and only if $n$ is an odd prime.
- Thomas Ordowski, Apr 13 2025
-/
def conjecture : Prop :=
  ∀ n : ℕ, 1 < n →
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)]

end OeisA224

/- ## [A000945](https://oeis.org/A000945) -/

namespace OeisA945

/-- `b n` is the product of the first `n` terms of the Euclid-Mullin sequence. -/
def b : ℕ → ℕ
  | 0 => 1
  | n + 1 => b n * Nat.minFac (b n + 1)

/-- The Euclid-Mullin sequence, extended by `a 0 = 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.minFac (b n + 1)

theorem a_0 : a 0 = 1 := by rfl

theorem a_1 : a 1 = 2 := by norm_num [a, b]

theorem a_2 : a 2 = 3 := by norm_num [a, b]

theorem a_3 : a 3 = 7 := by norm_num [a, b]

theorem a_4 : a 4 = 43 := by norm_num [a, b]

theorem a_5 : a 5 = 13 := by norm_num [a, b]

theorem a_6 : a 6 = 53 := by norm_num [a, b]

theorem a_7 : a 7 = 5 := by norm_num [a, b]

/-- Every term at a positive index is prime. -/
theorem prime_a_succ (n : ℕ) : (a (n + 1)).Prime := by
  have h : 0 < b n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => exact Nat.mul_pos ih (Nat.minFac_pos _)
  exact Nat.minFac_prime (show b n + 1 ≠ 1 by omega)

/-- A prime divides the running product exactly when it has already appeared. -/
theorem prime_dvd_b_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ∣ b n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = p := by
  induction n with
  | zero =>
    exact ⟨fun h ↦ (hp.not_dvd_one h).elim, fun ⟨i, hi, hi', _⟩ ↦ by omega⟩
  | succ n ih =>
    change p ∣ b n * a (n + 1) ↔ _
    rw [hp.dvd_mul, ih, Nat.prime_dvd_prime_iff_eq hp (prime_a_succ n)]
    constructor
    · rintro (⟨i, hi, hin, he⟩ | he)
      · exact ⟨i, hi, by omega, he⟩
      · exact ⟨n + 1, by omega, le_rfl, he.symm⟩
    · rintro ⟨i, hi, hin, he⟩
      rcases lt_or_eq_of_le hin with h | rfl
      · exact .inl ⟨i, hi, by omega, he⟩
      · exact .inr he.symm

/-- A later prime divides one more than a product divisible by every earlier prime. -/
theorem injective_a_succ : Function.Injective (fun n ↦ a (n + 1)) := by
  have h : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij he
    have hp := prime_a_succ j
    have hd := (prime_dvd_b_iff hp j).mpr ⟨i + 1, by omega, hij, he⟩
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp (Nat.minFac_dvd (b j + 1)))
  intro i j he
  exact le_antisymm (le_of_not_gt fun hji ↦ h j i hji he.symm)
    (le_of_not_gt fun hij ↦ h i j hij he)

/--
"Does the sequence ... contain every prime? ... [It] was considered by Guy and Nowakowski
and later by Shanks, [Wagstaff93] computed the sequence through the 43rd term. The
computational problem inherent in continuing the sequence further is the enormous size of the
numbers that must be factored. Already the number $a(1) \cdots a(43) + 1$ has 180 digits."
- [CrandallPomerance01]

See also [Mullin63].
-/
def every_prime_occurs : Prop :=
  ∀ p, p.Prime → ∃ n ≥ 1, a n = p

end OeisA945

/- ## [A001146](https://oeis.org/A001146) -/

namespace OeisA1146

/--
The primary defining sequence `a`.
$a(n) = 2^{2^n}$.
-/
def a (n : ℕ) : ℕ := 2 ^ (2 ^ n)

theorem a_0 : a 0 = 2 := by rfl

theorem a_1 : a 1 = 4 := by rfl

theorem a_2 : a 2 = 16 := by rfl

theorem a_3 : a 3 = 256 := by rfl

lemma n_add_two_le_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction' n, hn using Nat.le_induction with k hk ih
  · decide
  · calc
      k + 1 + 2 = k + 2 + 1 := by omega
      _ ≤ 2 ^ k + 1 := by exact Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := by
        apply Nat.add_le_add_left
        apply Nat.one_le_pow'
      _ = 2 ^ (k + 1) := by ring

/--
The forward direction: if $k = a(n)$ for $n \ge 2$, then $k^4 - 1$ divides $2^k - 1$.
-/
theorem divisibility_fact (n : ℕ) (hn : 2 ≤ n) : (((a n)^4 - 1) : ℕ) ∣ (2^(a n) - 1 : ℕ) := by
  let m := 2 ^ (2 ^ n - (n + 2))
  have h_exp : 2 ^ 2 ^ n = (2 ^ n * 4) * m := by
    dsimp [m]
    have h_four : 2 ^ n * 4 = 2 ^ (n + 2) := by
      calc
        2 ^ n * 4 = 2 ^ n * 2 ^ 2 := by rfl
        _ = 2 ^ (n + 2) := by rw [← pow_add]
    rw [h_four]
    rw [← pow_add]
    congr 1
    exact (Nat.add_sub_cancel' (n_add_two_le_two_pow n hn)).symm
  have H2 : 2 ^ a n = (a n ^ 4) ^ m := by
    dsimp [a, m]
    rw [← pow_mul, ← pow_mul]
    rw [← mul_assoc]
    congr 1
  rw [H2]
  exact Nat.sub_one_dvd_pow_sub_one (a n ^ 4) m

/-- Every solution of Hasler's divisibility condition is a multiple of four.
For $k = 4m+2$ the condition would make $2$ a square modulo $k^2+1$, in contradiction
to the second supplementary law of quadratic reciprocity. -/
theorem four_dvd_of_divisibility {k : ℕ} (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : 4 ∣ k := by
  by_contra hk
  have he : k % 2 = 0 := by
    by_contra ho
    have ho' : Odd k := Nat.odd_iff.mpr (by omega)
    have hodd := Nat.odd_iff.mp (show Odd (k ^ 4) from ho'.pow)
    have hd := (show 2 ∣ k ^ 4 - 1 by omega).trans h
    have he' : 2 ∣ 2 ^ k := dvd_pow_self _ (by omega)
    have hpos : 0 < 2 ^ k := by positivity
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = 4 * m + 2 := ⟨k / 4, by omega⟩
  let N := k ^ 2 + 1
  have h8 : N % 8 = 5 := by
    have hN : N = 8 * (2 * m ^ 2 + 2 * m) + 5 := by unfold N; rw [hm]; ring
    omega
  have hj : jacobiSym 2 N = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega : N % 2 = 1)),
      ZMod.χ₈_nat_eq_if_mod_eight, h8, show N % 2 = 1 by omega]
    decide
  have hi : (k : ZMod N) ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := ZMod N), ← Nat.cast_pow, ← Nat.cast_add]
    exact ZMod.natCast_self N
  have hN : N ∣ k ^ 4 - 1 := by
    refine ⟨k ^ 2 - 1, ?_⟩
    unfold N
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, ← pow_add, add_comm (k ^ 2) 1,
      Nat.add_sub_add_right]
  have hpow : (2 : ZMod N) ^ k = 1 := by
    have hd := (ZMod.natCast_eq_zero_iff _ _).mpr (hN.trans h)
    rw [Nat.cast_sub (Nat.one_le_pow' k 1), Nat.cast_pow, Nat.cast_two, Nat.cast_one,
      sub_eq_zero] at hd
    exact hd
  let A := (2 : ZMod N) ^ m
  let B := (2 : ZMod N) ^ (3 * m + 1)
  have hs : A ^ 2 = B ^ 2 := by
    unfold A B
    rw [← pow_mul, ← pow_mul, show (3 * m + 1) * 2 = m * 2 + k by omega,
      pow_add, hpow, mul_one]
  have hp : 2 * A * B = 1 := by
    unfold A B
    rw [← pow_succ', ← pow_add, show m + 1 + (3 * m + 1) = k by omega, hpow]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨A * (1 + k) + B * (1 - k), ?_⟩
  rw [Int.cast_ofNat]
  linear_combination -(A - B) ^ 2 * hi - 2 * (k : ZMod N) * hs - 2 * hp

/-- Hasler's reverse implication holds for every prime power. Parity forces the base to be
$2$, and for $k = 2^m$ the divisibility condition reduces to $4m \mid 2^m$. -/
theorem conjecture_of_isPrimePow {k : ℕ} (hk : IsPrimePow k)
    (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : ∃ n : ℕ, 2 ≤ n ∧ k = a n := by
  obtain ⟨p, m, hp, _, rfl⟩ := (isPrimePow_nat_iff k).mp hk
  have hp2 := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp
    ((by decide : 2 ∣ 4).trans (four_dvd_of_divisibility h))
  subst p
  rw [← pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one,
    Nat.sub_eq_zero_iff_le, ← pow_zero (2 : ℕ),
    Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))] at h
  have hd : m * 4 ∣ 2 ^ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨n, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_right m 4).trans hd)
  refine ⟨n, ?_, rfl⟩
  by_contra! hn
  interval_cases n <;> revert hd <;> decide

/--
I conjecture that { $a(n)$ ; $n>1$ } are the numbers such that $n^4-1$ divides $2^n-1$,
intersection of A247219 and A247165. - M. F. Hasler, Jul 25 2015
This formalizes the reverse direction.
-/
def conjecture : Prop :=
  ∀ k : ℕ, ((k^4 - 1) : ℕ) ∣ (2^k - 1 : ℕ) → k > 1 → ∃ n : ℕ, 2 ≤ n ∧ k = a n

/-- A solution cannot be one more than a prime power. Fermat's little theorem would
force this prime to be $3$, and the order of $2$ modulo $9$ rules out higher powers. -/
theorem not_isPrimePow_pred {k : ℕ} (hk : 1 < k) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    ¬IsPrimePow (k - 1) := by
  intro hpp
  obtain ⟨p, m, hp, hm, he⟩ := (isPrimePow_nat_iff _).mp hpp
  have hmod {d : ℕ} (hd : d ∣ k - 1) : (2 : ZMod d) ^ k = 1 := by
    have hx := (ZMod.natCast_eq_zero_iff _ _).mpr
      (hd.trans ((Nat.sub_one_dvd_pow_sub_one k 4).trans h))
    rwa [Nat.cast_sub (Nat.one_le_pow' k 1), Nat.cast_pow, Nat.cast_two, Nat.cast_one,
      sub_eq_zero] at hx
  have hp3 : p = 3 := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 := hmod (show p ∣ k - 1 by rw [← he]; exact dvd_pow_self _ hm.ne')
    rw [show k = p ^ m + 1 by omega, pow_succ, ZMod.pow_card_pow] at h2
    apply (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination h2
  subst p
  have hm2 : 2 ≤ m := by
    by_contra! hm2
    have hk4 : k = 4 := by rw [show m = 1 by omega, pow_one] at he; omega
    subst k
    exact (by decide : ¬(4 ^ 4 - 1 ∣ 2 ^ 4 - 1 : Prop)) h
  have h9 : 9 ∣ k - 1 := by rw [← he]; exact pow_dvd_pow 3 hm2
  have hs := congrArg (fun x : ZMod 9 => x ^ 2) (hmod h9)
  obtain ⟨j, hj⟩ := h9
  change ((2 : ZMod 9) ^ k) ^ 2 = 1 ^ 2 at hs
  rw [← pow_mul, show k * 2 = 6 * (3 * j) + 2 by omega, pow_add, pow_mul,
    show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, one_mul] at hs
  exact (by decide : (2 : ZMod 9) ^ 2 ≠ 1 ^ 2) hs

end OeisA1146

/- ## [A001157](https://oeis.org/A001157) -/

namespace OeisA1157

/-- a n is the sum of squares of divisors of $n$. -/
def a (n : ℕ) : ℕ :=
  n.divisors.sum fun d => d ^ 2

theorem a_1 : a 1 = 1 := by rfl

theorem a_2 : a 2 = 5 := by rfl

theorem a_3 : a 3 = 10 := by rfl

theorem a_4 : a 4 = 21 := by rfl

theorem a_5 : a 5 = 26 := by rfl

open Nat Finset ArithmeticFunction

/-- Reindexing by complementary divisors gives the reciprocal sum in Sun's formulation. -/
theorem sigma_div_pow_eq_sum {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (sigma k n : ℚ) / n ^ k = ∑ d ∈ n.divisors, 1 / (d : ℚ) ^ k := by
  rw [sigma_eq_sum_div, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [← div_eq_mul_inv, Nat.cast_pow, div_eq_div_iff (by positivity) (by positivity), one_mul,
    ← mul_pow, ← Nat.cast_mul, Nat.div_mul_cancel (mem_divisors.mp hd).1]

/-- For $k \ge 2$ all ratios in Sun's conjecture have integer part one. -/
theorem floor_sigma_div_pow {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    ⌊(sigma k n : ℚ) / n ^ k⌋ = 1 := by
  rw [sigma_div_pow_eq_sum hn, Int.floor_eq_iff, Int.cast_one]
  constructor
  · simpa using single_le_sum (f := fun d : ℕ ↦ 1 / (d : ℚ) ^ k)
      (fun _ _ ↦ by positivity) (Nat.one_mem_divisors.mpr hn.ne')
  · have hsub : n.divisors ⊆ Ico 1 (n + 1) :=
      fun _ hd ↦ mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.lt_succ_of_le (divisor_le hd)⟩
    calc
      _ ≤ ∑ d ∈ Ico 1 (n + 1), 1 / (d : ℚ) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ ∑ d ∈ Ico 1 (n + 1), ((-2 : ℚ) / ↑(d + 1) - (-2 : ℚ) / d) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
        have hd0 : (0 : ℚ) < d := by linarith
        apply (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd' hk)).trans
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ = (-2 : ℚ) / ↑(n + 1) - (-2 : ℚ) / ↑(1 : ℕ) :=
        sum_Ico_sub (fun d : ℕ ↦ (-2 : ℚ) / d) (by omega)
      _ < 1 + 1 := by
        have h : (-2 : ℚ) / ↑(n + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
        norm_num
        push_cast at h
        linarith

/-- Equal fractional parts give exactly the integer cross-product equation. -/
theorem fract_sigma_div_pow_eq_iff {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k) :
    Int.fract ((sigma k m : ℚ) / m ^ k) = Int.fract ((sigma k n : ℚ) / n ^ k) ↔
      sigma k m * n ^ k = sigma k n * m ^ k := by
  rw [Int.fract, Int.fract, floor_sigma_div_pow hm hk, floor_sigma_div_pow hn hk,
    sub_left_inj, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

/-- A number coprime to its divisor sum cannot occur in a counterexample. -/
theorem fract_ne_of_coprime {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k)
    (hne : m ≠ n) (hcop : m.Coprime (sigma k m)) :
    Int.fract ((sigma k m : ℚ) / m ^ k) ≠ Int.fract ((sigma k n : ℚ) / n ^ k) := by
  intro h
  have heq := (fract_sigma_div_pow_eq_iff hm hn hk).mp h
  have hmn : m ∣ n := by
    apply (Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp
    apply (hcop.pow_left k).dvd_of_dvd_mul_left
    rw [heq]
    exact dvd_mul_left _ _
  have hn' : n ∉ m.divisors :=
    fun hmem ↦ hne (Nat.dvd_antisymm hmn (mem_divisors.mp hmem).1)
  rw [Int.fract, Int.fract, floor_sigma_div_pow hm hk, floor_sigma_div_pow hn hk,
    sub_left_inj, sigma_div_pow_eq_sum hm, sigma_div_pow_eq_sum hn] at h
  exact (sum_lt_sum_of_subset (Nat.divisors_subset_of_dvd hn.ne' hmn)
    (Nat.mem_divisors_self n hn.ne') hn' (by positivity) (by intros; positivity)).ne h

/-- Sun's distinctness assertion whenever one of the inputs is a prime power. -/
theorem fract_ne_prime_pow {p e n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hk : 2 ≤ k) (hne : p ^ e ≠ n) :
    Int.fract ((sigma k (p ^ e) : ℚ) / (↑(p ^ e : ℕ) ^ k : ℚ)) ≠
      Int.fract ((sigma k n : ℚ) / n ^ k) := by
  refine fract_ne_of_coprime (pow_pos hp.pos e) hn hk hne (Nat.Coprime.pow_left e ?_)
  rw [hp.coprime_iff_not_dvd, sigma_apply_prime_pow hp, sum_range_succ', zero_mul, pow_zero]
  exact fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (Finset.dvd_sum fun i _ ↦
    dvd_pow_self _ (Nat.mul_pos (Nat.succ_pos i) (by omega : 0 < k)).ne')).mp h)

/-- On coprime indices the common ratio would be an integer, hence equal to one. -/
theorem fract_ne_of_coprime_indices {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k)
    (hne : m ≠ n) (hcop : m.Coprime n) :
    Int.fract ((sigma k m : ℚ) / m ^ k) ≠ Int.fract ((sigma k n : ℚ) / n ^ k) := by
  intro h
  have heq := (fract_sigma_div_pow_eq_iff hm hn hk).mp h
  have hunit {u : ℕ} (hu : 0 < u) (hd : u ^ k ∣ sigma k u) : u = 1 := by
    by_contra hne'
    obtain ⟨j, hj⟩ := hd
    apply fract_ne_of_coprime Nat.one_pos hu hk (Ne.symm hne') (Nat.coprime_one_left _)
    rw [hj, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity)]
    simp
  have hm' : m ^ k ∣ sigma k m := by
    apply (hcop.pow k k).dvd_of_dvd_mul_right
    rw [heq]
    exact dvd_mul_left _ _
  have hn' : n ^ k ∣ sigma k n := by
    apply (hcop.symm.pow k k).dvd_of_dvd_mul_right
    rw [← heq]
    exact dvd_mul_left _ _
  exact hne ((hunit hm hm').trans (hunit hn hn').symm)

/-- The fractional parts in Sun's conjecture are pairwise distinct on squarefree inputs. -/
theorem fract_ne_of_squarefree {m n k : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (hk : 2 ≤ k) (hne : m ≠ n) :
    Int.fract ((sigma k m : ℚ) / m ^ k) ≠ Int.fract ((sigma k n : ℚ) / n ^ k) := by
  intro h
  have heq := (fract_sigma_div_pow_eq_iff hm.ne_zero.bot_lt hn.ne_zero.bot_lt hk).mp h
  obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left n hm.ne_zero.bot_lt)
  have ha := hm.of_mul_left.ne_zero.bot_lt
  have hb := hn.of_mul_left.ne_zero.bot_lt
  apply fract_ne_of_coprime_indices ha hb hk (fun e ↦ hne (congrArg (· * g) e)) hab
  rw [fract_sigma_div_pow_eq_iff ha hb hk]
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hm),
    isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hn),
    mul_pow, mul_pow, mul_mul_mul_comm, mul_mul_mul_comm (sigma k b)] at heq
  exact Nat.mul_right_cancel (Nat.mul_pos (sigma_pos_iff.mpr hg) (pow_pos hg k)) heq

/--
Conjecture: For each k = 2,3,..., all the rational numbers
$\frac{\sigma_k(n)}{n^k} = \sum_{d|n} \frac{1}{d^k}$ (n = 1,2,3,...) have pairwise distinct
fractional parts. - Zhi-Wei Sun, Oct 15 2015
-/
def conjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ n₁ n₂ : ℕ, 0 < n₁ → 0 < n₂ → n₁ ≠ n₂ →
      Int.fract (↑((sigma k) n₁) / (↑n₁ ^ k : ℚ)) ≠
        Int.fract (↑((sigma k) n₂) / (↑n₂ ^ k : ℚ))

end OeisA1157

/- ## [A001599](https://oeis.org/A001599) -/

namespace OeisA1599

open scoped ArithmeticFunction.sigma

/-- A positive integer $n$ belongs to A001599 when
$\sigma_1(n) \mid n\sigma_0(n)$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n ∣ n * σ 0 n

theorem not_a_0 : ¬ A 0 := by
  simp [A]

theorem not_a_2 : ¬ A 2 := by
  unfold A
  decide

theorem not_a_3 : ¬ A 3 := by
  unfold A
  decide

theorem a_1 : A 1 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem a_6 : A 6 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem a_28 : A 28 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem a_140 : A 140 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem a_270 : A 270 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- For a harmonic number $n>1$, the divisor sum and $n$ have a common prime factor. -/
theorem not_coprime_sigma_one {n : ℕ} (hn : A n) (h : 1 < n) :
    ¬ n.Coprime (σ 1 n) := by
  intro hc
  have hd := hc.symm.dvd_of_dvd_mul_left hn.2
  have hlt : σ 0 n < σ 1 n := by
    rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_one_apply]
    simpa using (Finset.sum_lt_sum (s := n.divisors) (f := fun _ ↦ (1 : ℕ))
      (g := fun d ↦ d) (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨n, Nat.mem_divisors_self n hn.1.ne', h⟩)
  exact Nat.not_dvd_of_pos_of_lt (ArithmeticFunction.sigma_pos_iff.mpr hn.1) hlt hd

/-- No prime power is harmonic. -/
theorem not_a_of_isPrimePow {n : ℕ} (hn : IsPrimePow n) : ¬ A n := by
  intro h
  apply not_coprime_sigma_one h hn.one_lt
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  apply Nat.Coprime.pow_left
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero,
    hp.coprime_iff_not_dvd]
  have hd : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ ↦ dvd_pow_self p (Nat.succ_ne_zero i)
  rw [Nat.dvd_add_right hd]
  exact hp.not_dvd_one

/--
"Ore conjectured that 1 is the only odd harmonic number."

*Reference:* [A001599](https://oeis.org/A001599)
-/
def eq_one_of_odd_of_a : Prop :=
  ∀ {n : ℕ}, A n → Odd n → n = 1

end OeisA1599

/- ## [A002326](https://oeis.org/A002326) -/

namespace OeisA2326

/-- The multiplicative order of 2 modulo $2n+1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (2 * n + 1))

/-- Value of the sequence `a` at 0. -/
theorem a_0 : a 0 = 1 := by
  dsimp [a]
  exact Subsingleton.orderOf_eq (2 : ZMod 1)

/-- Value of the sequence `a` at 1. -/
theorem a_1 : a 1 = 2 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m; decide⟩

/-- Value of the sequence `a` at 2. -/
theorem a_2 : a 2 = 4 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Value of the sequence `a` at 3. -/
theorem a_3 : a 3 = 3 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Value of the sequence `a` at 4. -/
theorem a_4 : a 4 = 6 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Lifting the exponent computes the order at every positive power of an odd prime. -/
theorem a_prime_pow {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) :
    a ((p ^ k - 1) / 2) =
      orderOf (2 : ZMod p) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two ho
  have hc := Nat.coprime_two_left.mpr odd
  have hu : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr hc
  let d := orderOf (2 : ZMod p)
  have hd : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hu.ne_zero
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp.one_lt)
  have hm (m n : ℕ) : orderOf (2 : ZMod m) ∣ n ↔ m ∣ 2 ^ n - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide)),
      Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hlt (t : ℕ) (ht : t ≠ 0) :
      padicValNat p (2 ^ (d * t) - 1) = padicValNat p (2 ^ d - 1) + padicValNat p t := by
    rw [pow_mul]
    simpa only [one_pow] using padicValNat.pow_sub_pow odd (Nat.one_lt_pow hd0.ne' one_lt_two)
      ((hm p d).mp dvd_rfl) (hp.coprime_iff_not_dvd.mp (hc.symm.pow_right d)) ht
  have hv : padicValNat p (2 ^ (p - 1) - 1) = padicValNat p (2 ^ d - 1) := by
    obtain ⟨t, ht⟩ := hd
    have hn : ¬ p ∣ t := fun h ↦ Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos zero_lt_one) (ht.symm ▸ h.trans (dvd_mul_left t d))
    rw [ht, hlt t (by rintro rfl; simp at hn), padicValNat.eq_zero_of_not_dvd hn, add_zero]
  have h (t : ℕ) : orderOf (2 : ZMod (p ^ k)) ∣ d * t ↔
      p ^ (k - padicValNat p (2 ^ d - 1)) ∣ t := by
    by_cases ht : t = 0
    · simp [ht]
    rw [hm, padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.one_lt_pow
      (mul_ne_zero hd0.ne' ht) one_lt_two)).ne', hlt t ht, padicValNat_dvd_iff_le ht,
      Nat.sub_le_iff_le_add']
  have hpk := Nat.odd_iff.mp (show Odd (p ^ k) from odd.pow)
  rw [a, show 2 * ((p ^ k - 1) / 2) + 1 = p ^ k by omega, hv]
  apply Nat.dvd_antisymm ((h _).mpr dvd_rfl)
  obtain ⟨t, ht⟩ := (hm p _).mpr ((dvd_pow_self p hk.ne').trans
    ((hm (p ^ k) _).mp dvd_rfl : p ^ k ∣ 2 ^ orderOf (2 : ZMod (p ^ k)) - 1))
  rw [ht]
  exact Nat.mul_dvd_mul_left d ((h t).mp (dvd_of_eq ht))

/-- The order grows by a factor of $p$ precisely when $p^{k+1}$ does not divide
$2^{p-1}-1$. -/
theorem a_prime_pow_succ_iff {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) ↔
      ¬ p ^ (k + 1) ∣ 2 ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho))
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have hd := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hu.ne_zero) hn
  rw [a_prime_pow hp ho (Nat.succ_pos _), a_prime_pow hp ho hk, Nat.mul_left_comm p,
    Nat.mul_left_cancel_iff hd, ← pow_succ', Nat.pow_right_inj hp.two_le,
    padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' one_lt_two)).ne']
  omega

/-- The $k=2$ case suffices for the entire family, separately for each odd prime. -/
theorem conjecture1_iff_forall {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    a ((p ^ 3 - 1) / 2) = p * a ((p ^ 2 - 1) / 2) ↔
      ∀ k : ℕ, 2 ≤ k → a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ h 2 le_rfl⟩
  rw [a_prime_pow_succ_iff hp ho (by omega : 0 < k)]
  exact fun hd ↦ (a_prime_pow_succ_iff hp ho (by decide : 0 < 2)).mp h
    ((pow_dvd_pow p (Nat.succ_le_succ hk)).trans hd)

/-- Both conjectures hold for every odd prime $p<10000$, with no upper bound on $k$. -/
theorem a_prime_pow_succ_of_lt_10000 {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hb : p < 10000) (hk : 2 ≤ k) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  have h : ∀ i < 100, ∀ j < 100, let n := 100 * i + j
      2 ≤ n → ¬ n ^ 3 ∣ (2 : ℕ) ^ (n - 1) - 1 := by decide +kernel
  have h' := h (p / 100) (by omega) (p % 100) (by omega)
  rw [Nat.div_add_mod] at h'
  exact (conjecture1_iff_forall hp ho).mp
    ((a_prime_pow_succ_iff hp ho (by decide : 0 < 2)).mpr (h' hp.two_le)) k hk

/--
If $p$ is an odd prime then $a((p^3-1)/2) = p \cdot a((p^2-1)/2)$.
Because otherwise $a((p^3-1)/2) < p \cdot a((p^2-1)/2)$ iff $a((p^3-1)/2) = a((p-1)/2)$
for a prime $p$. Equivalently $p^3$ divides $2^{p-1}-1$, but no such prime $p$ is known.
- Thomas Ordowski, Feb 10 2014
-/
def conjecture1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    a ((p ^ 3 - 1) / 2) = p * a ((p ^ 2 - 1) / 2)

/--
A generalization of the previous conjecture: For each $k \ge 2$, if $p$ is an odd prime
then $a((p^{k+1}-1)/2) = p \cdot a((p^k-1)/2)$.
Computer testing of this generalized conjecture shows that there is no counterexample for $k$
and $p$ both up to 1000.
- [Ahmad J. Masad](https://oeis.org/wiki/User:Ahmad_J._Masad), Oct 17 2020

For each odd prime the two conjectures are equivalent by `conjecture1_iff_forall`.
-/
def conjecture2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ p : ℕ, p.Prime → p ≠ 2 →
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

/-- Any counterexample gives a Wieferich prime other than the two known examples. -/
theorem wieferich_of_counterexample {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 2 ≤ k)
    (h : a ((p ^ (k + 1) - 1) / 2) ≠ p * a ((p ^ k - 1) / 2)) :
    IsWieferichPrime p ∧ p ≠ 1093 ∧ p ≠ 3511 := by
  have hd : p ^ 3 ∣ 2 ^ (p - 1) - 1 := (pow_dvd_pow p (Nat.succ_le_succ hk)).trans
    (not_not.mp (mt (a_prime_pow_succ_iff hp ho (by omega : 0 < k)).mpr h))
  refine ⟨⟨hp, (pow_dvd_pow p (by decide : 2 ≤ 3)).trans hd⟩, ?_, ?_⟩
  · rintro rfl
    exact (by decide +kernel : ¬ 1093 ^ 3 ∣ (2 : ℕ) ^ (1093 - 1) - 1) hd
  · rintro rfl
    exact (by decide +kernel : ¬ 3511 ^ 3 ∣ (2 : ℕ) ^ (3511 - 1) - 1) hd

end OeisA2326

/- ## [A002407](https://oeis.org/A002407) -/

namespace OeisA2407

/-- A natural number is in A002407 when it is prime and is the difference of two consecutive
positive cubes. The addition equality avoids truncated subtraction in `ℕ`. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k > 0, p + k ^ 3 = (k + 1) ^ 3

theorem a_7 : A 7 := by
  refine ⟨by norm_num, 1, by norm_num, by norm_num⟩

theorem a_19 : A 19 := by
  refine ⟨by norm_num, 2, by norm_num, by norm_num⟩

theorem a_37 : A 37 := by
  refine ⟨by norm_num, 3, by norm_num, by norm_num⟩

theorem a_61 : A 61 := by
  refine ⟨by norm_num, 4, by norm_num, by norm_num⟩

theorem a_127 : A 127 := by
  refine ⟨by norm_num, 6, by norm_num, by norm_num⟩

theorem not_a_91 : ¬ A 91 := by
  norm_num [A, Nat.prime_def_lt]

/-- Hasler's quadratic description in [A002407](https://oeis.org/A002407).
The parameter zero gives $1$, which is excluded by primality. -/
theorem a_iff_quadratic {p : ℕ} : A p ↔ p.Prime ∧ ∃ k : ℕ, p = 3 * k * (k + 1) + 1 := by
  constructor
  · rintro ⟨hp, k, _, h⟩
    exact ⟨hp, k, by linarith only [h]⟩
  · rintro ⟨hp, k, rfl⟩
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one rfl)
    exact ⟨hp, k, hk, by ring⟩

/-- The equivalent square criterion of Somos in [A002407](https://oeis.org/A002407). -/
theorem a_iff_square {p : ℕ} : A p ↔ p.Prime ∧ ∃ s : ℕ, 4 * p = 1 + 3 * s ^ 2 := by
  rw [a_iff_quadratic]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k + 1, by ring⟩
  · rintro ⟨s, hs⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' s
    · have : 4 * p = 1 + 12 * k ^ 2 := by linarith only [hs]
      omega
    · exact ⟨k, by linarith only [hs]⟩

/-- The infinitude question is equivalent to primality at infinitely many inputs. -/
theorem infinite_iff_quadratic :
    {p : ℕ | A p}.Infinite ↔ {k : ℕ | (3 * k * (k + 1) + 1).Prime}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ 3 * k * (k + 1) + 1
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun k ↦ by dsimp [f]; linarith
  have hs : {p : ℕ | A p} = f '' {k | (f k).Prime} := by
    ext p
    rw [Set.mem_ofPred_eq, a_iff_quadratic]
    constructor
    · rintro ⟨hp, k, rfl⟩
      exact ⟨k, hp, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, k, rfl⟩
  rw [hs]
  exact Set.infinite_image_iff hf.injective.injOn

/--
This sequence is believed to be infinite.
-/
def conjecture : Prop :=
  {p : ℕ | A p}.Infinite

end OeisA2407

#print axioms OeisA2.prefix_length
#print axioms OeisA2.cursor_lt_prefix_length
#print axioms OeisA2.prefix_mem_one_or_two
#print axioms OeisA2.a_one_or_two
#print axioms OeisA2.a_0
#print axioms OeisA2.a_1
#print axioms OeisA2.a_2
#print axioms OeisA2.a_3
#print axioms OeisA2.a_4
#print axioms OeisA2.a_5
#print axioms OeisA2.a_6
#print axioms OeisA2.a_7
#print axioms OeisA2.a_8
#print axioms OeisA2.a_9
#print axioms OeisA2.a_10
#print axioms OeisA2.cursor_eq_a
#print axioms OeisA2.prefix_length_add_count
#print axioms OeisA2.density_one_iff_prefix_growth

#print axioms OeisA40.a_0
#print axioms OeisA40.a_1
#print axioms OeisA40.a_2
#print axioms OeisA40.a_3
#print axioms OeisA40.a_4
#print axioms OeisA40.exists_gt_log_log_sub_lt

#print axioms OeisA41.card_parts
#print axioms OeisA41.partitionNumber_3
#print axioms OeisA41.partitionNumber_4
#print axioms OeisA41.partitionNumber_5
#print axioms OeisA41.no_power_iff_prime_exponents
#print axioms OeisA41.no_power_of_le_five

#print axioms OeisA224.a_0
#print axioms OeisA224.a_1
#print axioms OeisA224.a_2
#print axioms OeisA224.a_3
#print axioms OeisA224.a_4
#print axioms OeisA224.a_eq_card_image
#print axioms OeisA224.a_le_half_of_not_prime
#print axioms OeisA224.exists_quotient_gt_four

#print axioms OeisA945.a_0
#print axioms OeisA945.a_1
#print axioms OeisA945.a_2
#print axioms OeisA945.a_3
#print axioms OeisA945.a_4
#print axioms OeisA945.a_5
#print axioms OeisA945.a_6
#print axioms OeisA945.a_7
#print axioms OeisA945.prime_a_succ
#print axioms OeisA945.prime_dvd_b_iff
#print axioms OeisA945.injective_a_succ

#print axioms OeisA1146.a_0
#print axioms OeisA1146.a_1
#print axioms OeisA1146.a_2
#print axioms OeisA1146.a_3
#print axioms OeisA1146.n_add_two_le_two_pow
#print axioms OeisA1146.divisibility_fact
#print axioms OeisA1146.four_dvd_of_divisibility
#print axioms OeisA1146.conjecture_of_isPrimePow
#print axioms OeisA1146.not_isPrimePow_pred

#print axioms OeisA1157.a_1
#print axioms OeisA1157.a_2
#print axioms OeisA1157.a_3
#print axioms OeisA1157.a_4
#print axioms OeisA1157.a_5
#print axioms OeisA1157.sigma_div_pow_eq_sum
#print axioms OeisA1157.floor_sigma_div_pow
#print axioms OeisA1157.fract_sigma_div_pow_eq_iff
#print axioms OeisA1157.fract_ne_of_coprime
#print axioms OeisA1157.fract_ne_prime_pow
#print axioms OeisA1157.fract_ne_of_coprime_indices
#print axioms OeisA1157.fract_ne_of_squarefree

#print axioms OeisA1599.not_a_0
#print axioms OeisA1599.not_a_2
#print axioms OeisA1599.not_a_3
#print axioms OeisA1599.a_1
#print axioms OeisA1599.a_6
#print axioms OeisA1599.a_28
#print axioms OeisA1599.a_140
#print axioms OeisA1599.a_270
#print axioms OeisA1599.not_coprime_sigma_one
#print axioms OeisA1599.not_a_of_isPrimePow

#print axioms OeisA2326.a_0
#print axioms OeisA2326.a_1
#print axioms OeisA2326.a_2
#print axioms OeisA2326.a_3
#print axioms OeisA2326.a_4
#print axioms OeisA2326.a_prime_pow
#print axioms OeisA2326.a_prime_pow_succ_iff
#print axioms OeisA2326.conjecture1_iff_forall
#print axioms OeisA2326.a_prime_pow_succ_of_lt_10000
#print axioms OeisA2326.wieferich_of_counterexample

#print axioms OeisA2407.a_7
#print axioms OeisA2407.a_19
#print axioms OeisA2407.a_37
#print axioms OeisA2407.a_61
#print axioms OeisA2407.a_127
#print axioms OeisA2407.not_a_91
#print axioms OeisA2407.a_iff_quadratic
#print axioms OeisA2407.a_iff_square
#print axioms OeisA2407.infinite_iff_quadratic
