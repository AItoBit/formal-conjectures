import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ModCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Zify
import Lean.Elab.Frontend
set_option autoImplicit false

/-! ## Denominator -/
section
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
/-
The definitions come from OEIS/17666, OEIS/5153 and FormalConjecturesForMathlib.
The odd multiperfect equivalence is due to LainsNL, PALOMAR-2026-12-06-000036.
We give a direct proof via a maximal practical multiple of the denominator.
The finite-set argument for extension builds on Batch03/Practical.
-/
-- import Mathlib.NumberTheory.ArithmeticFunction.Misc
-- import Mathlib.NumberTheory.Divisors
-- import Mathlib.Data.Nat.Squarefree
-- import Mathlib.Data.Nat.GCD.Basic
-- import Mathlib.Algebra.Order.BigOperators.Group.Finset
-- import Mathlib.Tactic.IntervalCases
-- import Mathlib.Tactic.ByContra

def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

def Nat.IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums n.divisors

namespace OeisA5153

def A (n : ℕ) : Prop :=
  0 < n ∧ Nat.IsPractical n

end OeisA5153

namespace OeisA17666

open OeisA5153 ArithmeticFunction
open scoped ArithmeticFunction.sigma

def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else n / Nat.gcd n (∑ d ∈ n.divisors, d)

def target : Prop := ∀ n : ℕ, 0 < n → OeisA5153.A (a n) → OeisA5153.A n

private theorem one_practical : A 1 := by
  refine ⟨by decide, fun m hm => ?_⟩
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private theorem term_le_sum {x d : ℕ} {s : Finset ℕ}
    (he : x = ∑ i ∈ s, i) (hd : d ∈ s) : d ≤ x := by
  rw [he]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd

/-- The practical hypothesis gives full coverage for every initial set of divisors. -/
private theorem cover_prefix {n : ℕ} (hn : A n) (b x : ℕ)
    (hx : x ≤ ∑ d ∈ n.divisors.filter (· ≤ b), d) :
    x ∈ subsetSums (↑(n.divisors.filter (· ≤ b)) : Set ℕ) := by
  induction b generalizing x with
  | zero =>
    have he : n.divisors.filter (· ≤ 0) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      exact (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hi).1).not_ge
        (Finset.mem_filter.mp hi).2
    rw [he, Finset.sum_empty] at hx
    exact ⟨∅, by simp, by rw [Finset.sum_empty]; exact Nat.eq_zero_of_le_zero hx⟩
  | succ b ih =>
    by_cases hb : b+1 ∈ n.divisors
    · have he : n.divisors.filter (· ≤ b+1) =
          insert (b+1) (n.divisors.filter (· ≤ b)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases h : i = b+1
        · subst i; simp [hb]
        · simp only [h, false_or]
          apply and_congr_right
          intro _
          omega
      by_cases h : x < b+1
      · obtain ⟨s, hs, es⟩ := hn.2 x (h.le.trans (Nat.le_of_dvd hn.1 (Nat.dvd_of_mem_divisors hb)))
        exact ⟨s, fun i hi => Finset.mem_filter.mpr
          ⟨hs hi, (term_le_sum es hi).trans h.le⟩, es⟩
      rw [he, Finset.sum_insert (by simp)] at hx
      obtain ⟨s, hs, es⟩ := ih (x-(b+1)) (by omega)
      have hnot : b+1 ∉ s := fun hi =>
        (Nat.not_succ_le_self b) (Finset.mem_filter.mp (hs hi)).2
      rw [he]
      refine ⟨insert (b+1) s, ?_, ?_⟩
      · intro i hi
        exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hi).imp_right (fun h => hs h))
      · rw [Finset.sum_insert hnot, ← es]
        omega
    · have he : n.divisors.filter (· ≤ b+1) = n.divisors.filter (· ≤ b) := by
        ext i
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro hi
        have h : i ≠ b+1 := fun h => hb (h ▸ hi)
        omega
      rw [he] at hx ⊢
      exact ih x hx

theorem full_coverage {n : ℕ} (hn : A n) {x : ℕ} (hx : x ≤ σ 1 n) :
    x ∈ subsetSums n.divisors := by
  have he : n.divisors.filter (· ≤ n) = n.divisors :=
    Finset.filter_true_of_mem fun _ hd => Nat.le_of_dvd hn.1 (Nat.dvd_of_mem_divisors hd)
  have h := cover_prefix hn n x (by rw [he, ← sigma_one_apply]; exact hx)
  rwa [he] at h

/-- Multiply a practical integer by any positive factor at most one plus its divisor sum. -/
theorem extend {n b : ℕ} (hn : A n) (hb : 0 < b) (hb' : b ≤ σ 1 n + 1) : A (n*b) := by
  have hnb := Nat.mul_pos hn.1 hb
  refine ⟨hnb, fun x hx => ?_⟩
  have hr := Nat.mod_lt x hb
  obtain ⟨s, hs, es⟩ := full_coverage hn (show x % b ≤ σ 1 n by omega)
  have hq : x/b ≤ n := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self x b).trans hx) hb
  obtain ⟨t, ht, et⟩ := hn.2 (x/b) hq
  let u := t.image (fun d => b*d)
  have hd : Disjoint s u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (ht hj)).1 hn.1
    exact (Nat.le_mul_of_pos_right b hj').not_gt ((term_le_sum es hi).trans_lt hr)
  refine ⟨s ∪ u, ?_, ?_⟩
  · intro d h
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hnb.ne'⟩
    rcases Finset.mem_union.mp h with h | h
    · exact (Nat.mem_divisors.mp (hs h)).1.trans (dvd_mul_right n b)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mul_comm n b]
      exact Nat.mul_dvd_mul_left b (Nat.mem_divisors.mp (ht hj)).1
  · rw [Finset.sum_union hd, ← es]
    unfold u
    rw [Finset.sum_image (by
      intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hb h), ← Finset.mul_sum, ← et]
    exact (Nat.mod_add_div x b).symm

theorem odd_not_practical {n : ℕ} (hn : 1 < n) (ho : Odd n) : ¬ A n := by
  intro h
  obtain ⟨s,hs,he⟩ := h.2 2 hn
  have ht : s ⊆ ({1} : Finset ℕ) := by
    intro i hi
    have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.dvd_of_mem_divisors (hs hi)))
    have hle := term_le_sum he hi
    exact Finset.mem_singleton.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) ht
  rw [← he, Finset.sum_singleton] at hle
  omega

theorem factor_denominator {n : ℕ} (hn : 0 < n) :
    n = a n * Nat.gcd n (σ 1 n) := by
  unfold a
  rw [if_neg hn.ne', sigma_one_apply, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- A failed input gives a multiperfect divisor of the quotient by *any*
practical divisor q divisible by the reduced denominator. -/
theorem obstruction_of_practical_divisor {n q t : ℕ} (hn : 0 < n)
    (hf : n = q*t) (hdq : a n ∣ q) (hd : A q) (hbad : ¬ A n) :
    ∃ r : ℕ, 1 < r ∧ Odd r ∧ r ∣ t ∧ r ∣ σ 1 r ∧
      ∀ b : ℕ, 1 < b → b ∣ r → σ 1 q + 1 < b := by
  classical
  let S := n.divisors.filter fun m => q ∣ m ∧ A m
  have hS : S.Nonempty := ⟨q, Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨⟨_,hf⟩,hn.ne'⟩,dvd_rfl,hd⟩⟩
  let m := S.max' hS
  have hm : m ∈ S := S.max'_mem hS
  obtain ⟨hmn,hdm,ham⟩ := Finset.mem_filter.mp hm
  obtain ⟨r,he⟩ := Nat.dvd_of_mem_divisors hmn
  have hr : 1 < r := by
    have hr0 : r ≠ 0 := by intro h; rw [h,mul_zero] at he; omega
    have hr1 : r ≠ 1 := by intro h; rw [h,mul_one] at he; exact hbad (he.symm ▸ ham)
    omega
  have hlarge : ∀ b : ℕ, 1 < b → b ∣ r → σ 1 m + 1 < b := by
    intro b hb hbr
    by_contra! h
    have hdiv : m*b ∣ n := by rw [he]; exact Nat.mul_dvd_mul_left _ hbr
    have hmem : m*b ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdiv,hn.ne'⟩,hdm.trans (dvd_mul_right m b),
        extend ham (by omega) h⟩
    have hle : m*b ≤ m := Finset.le_max' _ _ hmem
    exact (show m < m*b by simpa using Nat.mul_lt_mul_of_pos_left hb ham.1).not_ge hle
  have hs : m ≤ σ 1 m := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self m ham.1.ne')
  have hcop : ∀ c : ℕ, 0 < c → c ≤ σ 1 m → r.Coprime c := by
    intro c hc hle
    by_contra h
    obtain ⟨p,hp,hrp,hcp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hlt := hlarge p hp.one_lt hrp
    have := Nat.le_of_dvd hc hcp
    omega
  have hodd : Odd r := by
    have htwo : ¬2 ∣ r := fun h => by
      have := hlarge 2 (by decide) h
      have := ham.1
      omega
    exact Nat.odd_iff.mpr ((Nat.mod_two_eq_zero_or_one r).resolve_left
      (fun h => htwo (Nat.dvd_of_mod_eq_zero h)))
  have hrg : r ∣ t := by
    apply Nat.dvd_of_mul_dvd_mul_left hd.1
    exact (Nat.mul_dvd_mul hdm (dvd_refl r)).trans (dvd_of_eq (he.symm.trans hf))
  have hrg' : r ∣ Nat.gcd n (σ 1 n) := by
    have ha : 0 < a n := Nat.pos_of_dvd_of_pos hdq hd.1
    apply Nat.dvd_of_mul_dvd_mul_left ha
    exact (Nat.mul_dvd_mul (hdq.trans hdm) (dvd_refl r)).trans
      (dvd_of_eq (he.symm.trans (factor_denominator hn)))
  have hmult := hrg'.trans (Nat.gcd_dvd_right n (σ 1 n))
  rw [he, isMultiplicative_sigma.map_mul_of_coprime (hcop m ham.1 hs).symm] at hmult
  refine ⟨r,hr,hodd,hrg,(hcop _ (sigma_pos_iff.mpr ham.1) le_rfl).dvd_of_dvd_mul_left hmult,?_⟩
  have hsm : σ 1 q ≤ σ 1 m := by
    rw [sigma_one_apply, sigma_one_apply]
    exact Finset.sum_le_sum_of_subset (fun d h =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans hdm,ham.1.ne'⟩)
  intro b hb hbr
  exact (Nat.add_le_add_right hsm 1).trans_lt (hlarge b hb hbr)

/-- A failed input yields a multiperfect divisor of the cancelled part.
Every nontrivial divisor of this obstruction exceeds σ(a(n))+1. -/
theorem obstruction {n : ℕ} (hn : 0 < n) (hd : A (a n)) (hbad : ¬ A n) :
    ∃ r : ℕ, 1 < r ∧ Odd r ∧ r ∣ Nat.gcd n (σ 1 n) ∧ r ∣ σ 1 r ∧
      ∀ b : ℕ, 1 < b → b ∣ r → σ 1 (a n) + 1 < b := by
  exact obstruction_of_practical_divisor hn (factor_denominator hn) dvd_rfl hd hbad

theorem target_iff_no_odd_multiperfect :
    target ↔ ∀ r : ℕ, 1 < r → Odd r → ¬ r ∣ σ 1 r := by
  constructor
  · intro h r hr ho hdiv
    have hpos : 0 < r := by omega
    have ha : a r = 1 := by
      rw [a, if_neg hpos.ne', ← sigma_one_apply, Nat.gcd_eq_left hdiv, Nat.div_self hpos]
    exact odd_not_practical hr ho (h r hpos (ha.symm ▸ one_practical))
  · intro h n hn hd
    by_contra hbad
    obtain ⟨r,hr,ho,_,hdiv,_⟩ := obstruction hn hd hbad
    exact h r hr ho hdiv

/-- The greatest prime factor cannot divide the divisor sum in the squarefree case. -/
theorem not_squarefree_obstruction {r : ℕ} (hr : 1 < r) (ho : Odd r) (hd : r ∣ σ 1 r) :
    ¬ Squarefree r := by
  intro hsq
  have hr0 : r ≠ 0 := by omega
  have hpos : r.primeFactors.Nonempty := ⟨r.minFac, Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hr.ne',Nat.minFac_dvd _,hr0⟩⟩
  let p := r.primeFactors.max' hpos
  have hmem : p ∈ r.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp,hpr,_⟩ := Nat.mem_primeFactors.mp hmem
  have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho hpr)
  have hpu : p.Coprime (σ 1 r) := by
    rw [← (isMultiplicative_sigma (k := 1)).prod_primeFactors hsq]
    refine Nat.Coprime.prod_right ?_
    intro q hq
    have hqle : q ≤ p := Finset.le_max' _ _ hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.mem_primeFactors.mp hq).2.1)
    have he : σ 1 q = 1 + q := by
      simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hqpr)
    rw [he,hp.coprime_iff_not_dvd]
    intro hdiv
    have hpa := Nat.le_of_dvd (show 0 < 1+q by omega) hdiv
    have hneq : p ≠ q := by
      intro heq
      have hqdiv : p ∣ q := dvd_of_eq heq
      exact hp.not_dvd_one ((Nat.dvd_add_left hqdiv).mp hdiv)
    omega
  exact hp.coprime_iff_not_dvd.mp hpu (hpr.trans hd)

/-- Coleman for a squarefree cancelled part, which allows nonsquarefree inputs. -/
theorem of_squarefree_gcd {n : ℕ} (hn : 0 < n) (h : Squarefree (Nat.gcd n (σ 1 n)))
    (hd : A (a n)) : A n := by
  by_contra hbad
  obtain ⟨r,hr,ho,hrg,hm,_⟩ := obstruction hn hd hbad
  exact not_squarefree_obstruction hr ho hm (h.squarefree_of_dvd hrg)

/-- A cubic bound for the complementary cofactor of a practical multiple of a(n). -/
theorem of_small_quotient {n q t : ℕ} (hn : 0 < n)
    (hf : n = q*t) (hdq : a n ∣ q) (hd : A q)
    (hsmall : t < (σ 1 q + 2)^3) : A n := by
  by_contra hbad
  obtain ⟨r,hr,ho,hrg,hm,hlarge⟩ := obstruction_of_practical_divisor hn hf hdq hd hbad
  apply not_squarefree_obstruction hr ho hm
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpr
  have hpr' : p ∣ r := (dvd_mul_right p p).trans hpr
  obtain ⟨u,ht⟩ := hpr
  have ht1 : 1 < u := by
    have ht0 : u ≠ 0 := by intro h; rw [h,mul_zero] at ht; omega
    have htne : u ≠ 1 := by
      intro he
      have hpp : p ∣ σ 1 r := hpr'.trans hm
      rw [he,mul_one,←pow_two] at ht
      rw [ht,sigma_one_apply_prime_pow hp, Finset.sum_range_succ',pow_zero] at hpp
      have hx : p ∣ ∑ i ∈ Finset.range 2, p^(i+1) :=
        Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
      exact hp.not_dvd_one ((Nat.dvd_add_right hx).mp hpp)
    omega
  have hpt : σ 1 q+2 ≤ p := hlarge p hp.one_lt hpr'
  have htt : σ 1 q+2 ≤ u := hlarge u ht1 (by rw [ht]; exact dvd_mul_left _ _)
  have hgpos : 0 < t := Nat.pos_of_dvd_of_pos (show t ∣ n by rw [hf]; exact dvd_mul_left _ _) hn
  have bound := Nat.le_of_dvd hgpos hrg
  rw [ht] at bound
  exact hsmall.not_ge (by
    rw [pow_succ, pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hpt hpt) htt).trans bound)

/-- Coleman in a range depending on the denominator. -/
theorem of_small_gcd {n : ℕ} (hn : 0 < n)
    (hsmall : Nat.gcd n (σ 1 n) < (σ 1 (a n) + 2)^3) (hd : A (a n)) : A n := by
  exact of_small_quotient hn (factor_denominator hn) dvd_rfl hd hsmall

/-- Fold any power of two from the cancelled part into the denominator. -/
theorem of_small_odd_part {n k t : ℕ} (hn : 0 < n)
    (hfac : Nat.gcd n (σ 1 n) = 2^k*t)
    (hsmall : t < (σ 1 (a n * 2^k) + 2)^3) (hd : A (a n)) : A n := by
  have he : n = a n * 2^k * t := by
    rw [Nat.mul_assoc, ← hfac]
    exact factor_denominator hn
  refine of_small_quotient hn he (dvd_mul_right _ _) ?_ hsmall
  clear hfac hsmall he
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have hpos : 0 < σ 1 (a n * 2^k) := sigma_pos_iff.mpr ih.1
    exact extend ih (by decide) (by omega)

end OeisA17666
end

/-! ## Hankel -/
section
/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
The definition, question and certificate at index 4 come from
FormalConjectures/OEIS/24356.lean at 9c07ad104a66d835e6318480010d5c17f940adec.
-/
-- import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
-- import Mathlib.LinearAlgebra.Matrix.Notation
-- import Mathlib.LinearAlgebra.Matrix.Adjugate
-- import Mathlib.NumberTheory.PrimeCounting
-- import Mathlib.Data.Fintype.Pigeonhole
-- import Mathlib.Algebra.Field.ZMod
-- import Mathlib.Order.Interval.Finset.Basic
-- import Mathlib.Tactic.ByContra
-- import Mathlib.Tactic.SimpRw
-- import Mathlib.Tactic.FinCases
-- import Mathlib.Tactic.NormNum

namespace OeisA24356

noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun (i j : Fin n) ↦ (Nat.nth Nat.Prime (i.val + j.val) : ℤ))

def target : Prop := ∀ n : ℕ, a n = 0 ↔ n = 4

theorem a_4 : a 4 = 0 := by
  unfold a
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have h5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count hp13
  have h6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count hp17
  have hM :
      (Matrix.of fun (i j : Fin 4) ↦ (Nat.nth Nat.Prime (i.val + j.val) : ℤ)) =
        !![(2 : ℤ), 3, 5, 7; 3, 5, 7, 11; 5, 7, 11, 13; 7, 11, 13, 17] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
        Nat.nth_prime_four_eq_eleven, h5, h6]
  rw [hM]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (v := ![(6 : ℤ), -3, -2, 1]) (i := 0)
  · decide
  · norm_num [nonZeroDivisors]

open Finset
open scoped Matrix Classical

section Hankel
variable {K : Type*} [Field K]

/-- The leading Hankel matrix of a sequence. -/
def H (s : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => s (i.val + j.val)

/-- Annihilation of consecutive windows of the sequence by a fixed vector. -/
def residual (s : ℕ → K) {r : ℕ} (v : Fin r → K) (i : ℕ) : K :=
  ∑ j : Fin r, s (i + j.val) * v j

private theorem window {s : ℕ → K} {n : ℕ} {v : Fin n → K}
    (hv : H s n *ᵥ v = 0) (i : ℕ) (hi : i < n) : residual s v i = 0 :=
  congrFun hv ⟨i, hi⟩

private theorem support_point {n : ℕ} {v : Fin n → K} (hv : v ≠ 0) :
    (univ.filter fun j => v j ≠ 0).Nonempty := by
  by_contra h
  apply hv
  funext j
  by_contra hj
  exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩

/-- A nonzero kernel vector of a larger Hankel matrix cannot be supported
inside a nonsingular leading block. -/
private theorem support_outside {s : ℕ → K} {n m : ℕ} (hn : (H s n).det ≠ 0)
    (hle : n ≤ m) {w : Fin m → K} (hker : H s m *ᵥ w = 0)
    (u : Fin m) (hu : w u ≠ 0) (hmax : ∀ j, w j ≠ 0 → j.val ≤ u.val) :
    n ≤ u.val := by
  by_contra! hlt
  let e : Fin n → Fin m := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hle⟩
  have he : Function.Injective e := by
    intro i j h
    have heq := congrArg (fun a : Fin m => a.val) h
    exact Fin.ext heq
  have hsmall : H s n *ᵥ (w ∘ e) = 0 := by
    funext i
    change (∑ j : Fin n, s (i.val + j.val) * w (e j)) = 0
    refine Eq.trans ?_ (window hker i.val (lt_of_lt_of_le i.isLt hle))
    unfold residual
    refine Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)
    intro j hj
    have hz : w j = 0 := by
      by_contra h
      exact hj ⟨⟨j.val,lt_of_le_of_lt (hmax j h) hlt⟩,rfl⟩
    rw [hz, mul_zero]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hn hsmall
  exact hu (congrFun hz ⟨u.val,hlt⟩)

/-- A first failure of the recurrence obtained at a singular block
forces the next nonsingular block at exactly the failure index plus one. -/
theorem first_failure {s : ℕ → K} {n m : ℕ} (hn : (H s n).det ≠ 0)
    (hle : n ≤ m) (v : Fin (n+1) → K)
    (hprev : ∀ i < m, residual s v i = 0) (hm : residual s v m ≠ 0) :
    (H s (m+1)).det ≠ 0 := by
  classical
  intro hs
  obtain ⟨w, hw, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨u, hu, hmax⟩ := exists_max_image _ Fin.val (support_point hw)
  have hnu := (mem_filter.mp hu).2
  have hub (j) (hj : w j ≠ 0) : j.val ≤ u.val :=
    hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have hlu := support_outside hn (by omega) hker u hnu hub
  let t := m-u.val
  have he : (∑ j : Fin (m+1), residual s v (t+j.val) * w j) = 0 := by
    simp only [residual, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    calc
      _ = (∑ j : Fin (m+1), s (t+i.val+j.val) * w j) * v i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show t+j.val+i.val = t+i.val+j.val by omega, mul_right_comm]
      _ = 0 := by
        change residual s w (t+i.val) * v i = 0
        rw [window hker (t+i.val) (by unfold t; omega), zero_mul]
  rw [Finset.sum_eq_single_of_mem u (mem_univ _) ?_] at he
  · rw [show t+u.val = m by unfold t; omega] at he
    exact mul_ne_zero hm hnu he
  · intro j _ hne
    by_cases hz : w j = 0
    · rw [hz,mul_zero]
    have huj := hub j hz
    have hne' : j.val ≠ u.val := fun h => hne (Fin.ext h)
    rw [hprev (t+j.val) (by unfold t; omega),zero_mul]

/-- If all longer leading Hankel blocks are singular, the last invertible
one leads to a linear relation valid on every consecutive window. -/
theorem recurrence_of_last {s : ℕ → K} {n : ℕ} (hn : (H s n).det ≠ 0)
    (hlast : ∀ k > n, (H s k).det = 0) :
    ∃ v : Fin (n+1) → K, v ≠ 0 ∧ ∀ i, residual s v i = 0 := by
  classical
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hlast _ (Nat.lt_succ_self n))
  refine ⟨v,hv,?_⟩
  by_contra! hex
  let m := Nat.find hex
  have hm : residual s v m ≠ 0 := Nat.find_spec hex
  have hn' : n ≤ m := by
    by_contra! h
    exact hm (window hker _ (by omega))
  have hp : ∀ i < m, residual s v i = 0 := by
    intro i hi
    by_contra h
    exact (Nat.find_min hex hi) h
  exact first_failure hn hn' v hp hm (hlast _ (by omega))

/-- One zero at B and no subsequent zeros rule out a global linear
relation of width n+1 for n ≤ B over a finite field. -/
theorem isolated_zero [Finite K] {s : ℕ → K} {n B : ℕ} (hn : n ≤ B)
    (hB : s B = 0) (hlate : ∀ i > B, s i ≠ 0)
    {v : Fin (n+1) → K} (hv : v ≠ 0) (hrec : ∀ i, residual s v i = 0) : False := by
  classical
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ Fin.val (support_point hv)
  have hnt := (mem_filter.mp ht).2
  let state (i : ℕ) : Fin (n+1) → K := fun j => s (B+1+i+j.val)
  have hrep : ∃ x y : ℕ, x < y ∧ state x = state y := by
    obtain ⟨x,y,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite state
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,he.symm⟩
  obtain ⟨x,y,hxy,hst⟩ := hrep
  let d := y-x
  let S := (range (B+1+x)).filter fun i => s i ≠ s (i+d)
  have hbS : B ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by
    rw [hB]; exact Ne.symm (hlate (B+d) (by unfold d; omega))⟩
  let j := S.max' ⟨B,hbS⟩
  have hj := mem_filter.mp (S.max'_mem ⟨B,hbS⟩)
  have hjb : B ≤ j := le_max' _ B hbS
  have hjx : j < B+1+x := mem_range.mp hj.1
  have hdif : s j ≠ s (j+d) := hj.2
  have agree (i : ℕ) (hi : j < i) (hu : i ≤ j+n) : s i = s (i+d) := by
    by_cases h : i < B+1+x
    · by_contra hne
      exact hi.not_ge (le_max' S i (mem_filter.mpr ⟨mem_range.mpr h,hne⟩))
    · let r : Fin (n+1) := ⟨i-(B+1+x),by omega⟩
      have he := congrFun hst r
      change s (B+1+x+r.val) = s (B+1+y+r.val) at he
      rwa [show B+1+x+r.val = i by
             change B+1+x+(i-(B+1+x)) = i
             omega,
        show B+1+y+r.val = i+d by
          change B+1+y+(i-(B+1+x)) = i+(y-x)
          omega] at he
  let b := j-t.val
  have hz : (∑ k : Fin (n+1), (s (b+k.val) - s (b+k.val+d)) * v k) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    simp_rw [show ∀ k : Fin (n+1), b+k.val+d = b+d+k.val from fun _ => by omega]
    exact sub_eq_zero.mpr ((hrec b).trans (hrec (b+d)).symm)
  rw [Finset.sum_eq_single_of_mem t (mem_univ _) ?_] at hz
  · rw [show b+t.val = j by unfold b; omega] at hz
    exact mul_ne_zero (sub_ne_zero.mpr hdif) hnt hz
  · intro k _ hne
    by_cases hvk : v k = 0
    · rw [hvk,mul_zero]
    have htk : t.val ≤ k.val := hmin k (mem_filter.mpr ⟨mem_univ _,hvk⟩)
    have hne' : k.val ≠ t.val := fun h => hne (Fin.ext h)
    rw [agree (b+k.val) (by unfold b; omega) (by unfold b; omega), sub_self, zero_mul]

theorem later_unit [Finite K] {s : ℕ → K} {B : ℕ} (hB : s B = 0)
    (hlate : ∀ i > B, s i ≠ 0) : ∃ k > B, (H s k).det ≠ 0 := by
  classical
  by_contra! h
  let S := (range (B+1)).filter fun i => (H s i).det ≠ 0
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [H]⟩
  let n := S.max' ⟨0,h0⟩
  have hn := mem_filter.mp (S.max'_mem ⟨0,h0⟩)
  have hnB : n ≤ B := Nat.le_of_lt_succ (mem_range.mp hn.1)
  have hlast (k : ℕ) (hk : n < k) : (H s k).det = 0 := by
    by_cases hkB : B < k
    · exact h k hkB
    by_contra hu
    exact hk.not_ge (le_max' S k (mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩))
  obtain ⟨v,hv,hr⟩ := recurrence_of_last hn.2 hlast
  exact isolated_zero hnB hB hlate hv hr

end Hankel

/-- For every B there is a later leading determinant that is nonzero even
modulo the prime at index B. -/
theorem later_nonzero_mod (B : ℕ) : ∃ k > B, ¬ Nat.nth Nat.Prime B ∣ (a k).natAbs := by
  let p := Nat.nth Nat.Prime B
  have hp : p.Prime := Nat.prime_nth_prime B
  let : Fact p.Prime := ⟨hp⟩
  let s : ℕ → ZMod p := fun i => (Nat.nth Nat.Prime i : ZMod p)
  have hz : s B = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  have hn (i : ℕ) (hi : B < i) : s i ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff (Nat.nth Nat.Prime i) p).mp h
    have he := ((Nat.prime_nth_prime i).dvd_iff_eq hp.ne_one).mp hd
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime hi).ne he.symm
  obtain ⟨k,hk,hu⟩ := later_unit hz hn
  refine ⟨k,hk,?_⟩
  intro hd
  have hz' : (a k : ZMod p) = 0 := by
    have h' : (p : ℤ) ∣ a k := Int.natCast_dvd.mpr hd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h'
  unfold a at hz'
  rw [Int.cast_det] at hz'
  apply hu
  have he : H s k = (Matrix.of fun i j : Fin k =>
      (Nat.nth Nat.Prime (i.val+j.val) : ℤ)).map (fun x => (x : ZMod p)) := by
    ext i j
    simp [H,s]
  rw [he]
  exact hz'

theorem infinitely_many_nonzero : {k : ℕ | a k ≠ 0}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨k,hk,hd⟩ := later_nonzero_mod B
  exact ⟨k,fun hz => hd (by rw [hz]; simp),hk⟩

end OeisA24356
end

/-! ## Home -/
section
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
-- import Mathlib.Data.Nat.Digits.Lemmas
-- import Mathlib.Data.Nat.Factors
-- import Mathlib.Data.Nat.ModEq
-- import Mathlib.Logic.Function.Iterate
-- import Mathlib.Tactic.Linarith
-- import Mathlib.Tactic.NormNum
-- import Mathlib.Tactic.NormNum.Prime
-- import Mathlib.Tactic.Ring
-- import Mathlib.Tactic.Zify

/-!
# OEIS A037274 · Quantitative escape before a home prime

Definitions and the prime fixed-point lemma are adapted from
FormalConjectures/OEIS/37274.lean at 9c07ad104a66d835e6318480010d5c17f940adec.
-/

namespace OeisA37274


/-- The number of decimal digits of a natural number, counting zero as one digit. -/
def decimalDigitCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else (Nat.digits 10 n).length

/-- Append the decimal digits of `b` to those of `a`. -/
def decimalAppend (a b : ℕ) : ℕ :=
  a * 10 ^ decimalDigitCount b + b

/-- Concatenate the prime factors of `n` in nondecreasing order, retaining multiplicity. -/
def primeFactorSplice (n : ℕ) : ℕ :=
  n.primeFactorsList.foldl decimalAppend 0

/-- A starting value reaches a prime after finitely many prime-factor splicing steps. -/
def ReachesPrime (n : ℕ) : Prop :=
  ∃ k : ℕ, ((primeFactorSplice^[k]) n).Prime

def target : Prop := ∀ n : ℕ, 2 ≤ n → ReachesPrime n

theorem primeFactorSplice_prime {p : ℕ} (hp : p.Prime) : primeFactorSplice p = p := by
  simp [primeFactorSplice, Nat.primeFactorsList_prime hp, decimalAppend]

/-- A prime cannot be either of the last two numbers below a positive power of ten. -/
theorem prime_digit_slack {p : ℕ} (hp : p.Prime) :
    p + 3 ≤ 10 ^ decimalDigitCount p := by
  have hlt : p < 10 ^ decimalDigitCount p := by
    rw [decimalDigitCount, if_neg hp.ne_zero]
    exact Nat.lt_base_pow_length_digits (b := 10) (by decide)
  have hd : 1 ≤ decimalDigitCount p := by
    by_contra! h
    rw [show decimalDigitCount p = 0 by omega, pow_zero] at hlt
    exact hp.one_lt.not_gt hlt
  have h10 : 10 ≤ 10 ^ decimalDigitCount p :=
    Nat.pow_le_pow_right (by decide : 10 > 0) hd
  by_contra! h
  have hc : 2 ≤ p := hp.two_le
  rcases (show p+1 = 10 ^ decimalDigitCount p ∨ p+2 = 10 ^ decimalDigitCount p by omega)
    with h1 | h2
  · have h3 := (show 10 ≡ 1 [MOD 3] by decide).pow (decimalDigitCount p)
    rw [← h1, one_pow] at h3
    change (p+1) % 3 = 1 at h3
    exact Nat.not_prime_of_dvd_of_lt (show 3 ∣ p by omega) (by decide) (by omega) hp
  · have h2d : 2 ∣ 10 ^ decimalDigitCount p :=
      (by decide : 2 ∣ 10).trans (dvd_pow_self _ (by omega))
    rw [← h2] at h2d
    exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ p by omega) (by decide) (by omega) hp

/-- Appending a list of decimal blocks multiplies the prefix by at least their product. -/
theorem prod_le_append (l : List ℕ) (x : ℕ) :
    x * l.prod ≤ l.foldl decimalAppend x := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    have hb : b ≤ 10 ^ decimalDigitCount b := by
      by_cases h : b = 0
      · rw [h]; exact Nat.zero_le _
      rw [decimalDigitCount, if_neg h]
      exact (Nat.lt_base_pow_length_digits (b := 10) (by decide)).le
    have he : x*b ≤ decimalAppend x b :=
      (Nat.mul_le_mul_left x hb).trans (Nat.le_add_right _ _)
    rw [List.prod_cons, ← mul_assoc, List.foldl_cons]
    exact (Nat.mul_le_mul_right _ he).trans (ih _)

/-- A composite step has a gap of at least the square root of twelve times the input. -/
theorem splice_gap {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    12 * n ≤ (primeFactorSplice n - n)^2 := by
  have he := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  obtain ⟨a,b,l,h⟩ : ∃ a b l, n.primeFactorsList = a :: b :: l := by
    cases hx : n.primeFactorsList with
    | nil => exact False.elim ((Nat.primeFactorsList_ne_nil n).mpr hn hx)
    | cons a t =>
      cases t with
      | nil =>
        have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hx]; simp)
        rw [hx, List.prod_singleton] at he
        exact False.elim (hc (he ▸ ha))
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [h]; simp)
  rw [h, List.prod_cons, List.prod_cons, ← mul_assoc] at he
  have ht : 1 ≤ l.prod := by
    by_contra! h0
    rw [show l.prod = 0 by omega, mul_zero] at he
    omega
  have hadd : a*b + (3*a+b) ≤ decimalAppend a b := by
    unfold decimalAppend
    nlinarith [Nat.mul_le_mul_left a (prime_digit_slack hb)]
  have hsp : n + (3*a+b)*l.prod ≤ primeFactorSplice n := by
    rw [primeFactorSplice, h, List.foldl_cons, List.foldl_cons,
      show decimalAppend 0 a = a by simp [decimalAppend], ← he, ← add_mul]
    exact (Nat.mul_le_mul_right _ hadd).trans (prod_le_append _ _)
  have hs : 12*(a*b) ≤ (3*a+b)^2 := by
    zify
    nlinarith [sq_nonneg (3*(a : ℤ) - b)]
  calc
    12*n = 12*(a*b)*l.prod := by rw [← he, mul_assoc 12]
    _ ≤ (3*a+b)^2 * l.prod^2 :=
      Nat.mul_le_mul hs (by nlinarith)
    _ = ((3*a+b)*l.prod)^2 := (mul_pow _ _ _).symm
    _ ≤ (primeFactorSplice n - n)^2 := Nat.pow_le_pow_left (by omega) 2

/-- Three or more prime factors force the stronger gap lower bound `n^(2/3)`. -/
theorem gap_of_three_factors {n a b c : ℕ} {l : List ℕ}
    (h : n.primeFactorsList = a :: b :: c :: l) :
    n^2 ≤ (primeFactorSplice n - n)^3 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have he := Nat.prod_primeFactorsList hn
  rw [h, List.prod_cons, List.prod_cons, List.prod_cons] at he
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  rw [h] at hs
  have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
  have hac : a ≤ c := (List.pairwise_cons.mp hs).1 c (by simp)
  have ht : 1 ≤ l.prod := by
    by_contra! h0
    rw [show l.prod = 0 by omega, mul_zero, mul_zero, mul_zero] at he
    exact hn he.symm
  have ha : a^2 ≤ b * (c * l.prod) := by
    rw [sq]
    exact Nat.mul_le_mul hab (hac.trans (Nat.le_mul_of_pos_right c ht))
  have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [h]; simp)
  have hadd : a*b + b ≤ decimalAppend a b := by
    unfold decimalAppend
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (by have := prime_digit_slack hb; omega)) _
  have hg : n + b * (c * l.prod) ≤ primeFactorSplice n := by
    rw [primeFactorSplice, h, List.foldl_cons, List.foldl_cons,
      show decimalAppend 0 a = a by simp [decimalAppend], ← he, ← mul_assoc a, ← add_mul]
    have htail := prod_le_append (c :: l) (decimalAppend a b)
    rw [List.prod_cons] at htail
    exact (Nat.mul_le_mul_right _ hadd).trans htail
  calc
    n^2 = a^2 * (b * (c * l.prod))^2 := by rw [← he, mul_pow]
    _ ≤ b * (c * l.prod) * (b * (c * l.prod))^2 := Nat.mul_le_mul_right _ ha
    _ = (b * (c * l.prod))^3 := by ring
    _ ≤ (primeFactorSplice n - n)^3 := Nat.pow_le_pow_left (by omega) 3

/-- Twelve is the greatest *integer* coefficient valid for all composite inputs. -/
theorem gap_coefficient (c : ℕ) :
    (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → c * n ≤ (primeFactorSplice n - n)^2) ↔ c ≤ 12 := by
  constructor
  · intro h
    have h21 : primeFactorSplice 21 = 37 := by
      norm_num [primeFactorSplice, decimalAppend, decimalDigitCount, Nat.primeFactorsList]
    have hle := h 21 (by decide) (by decide)
    rw [h21] at hle
    norm_num at hle
    omega
  · intro h n hn hc
    exact (Nat.mul_le_mul_right n h).trans (splice_gap hn hc)

/-- Every composite input increases strictly. -/
theorem splice_gt {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) : n < primeFactorSplice n := by
  have h := splice_gap hn hc
  by_contra! hle
  rw [Nat.sub_eq_zero_of_le hle] at h
  norm_num at h
  omega

/-- Every still-composite orbit is at least quadratic in the step number. -/
theorem quadratic_growth {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (hc : ¬ (primeFactorSplice^[k] n).Prime) :
    n + 2*k*(k+2) ≤ primeFactorSplice^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hc ⊢
    let x := primeFactorSplice^[k] n
    have hx : ¬ x.Prime := by
      intro hp
      apply hc
      change (primeFactorSplice x).Prime
      rw [primeFactorSplice_prime hp]
      exact hp
    have hl : n + 2*k*(k+2) ≤ x := ih hx
    have hn4 : 4 ≤ n := by
      by_contra! hu
      have hp : n.Prime := by
        rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> decide
      apply hx
      unfold x
      rw [Function.iterate_fixed (primeFactorSplice_prime hp)]
      exact hp
    have hd : 4*k+6 ≤ primeFactorSplice x - x := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left
        (show primeFactorSplice x - x ≤ 4*k+5 by omega) 2
      have hg := splice_gap (n := x) (by omega) hx
      nlinarith
    have he : n + 2*k.succ*(k.succ+2) = n + 2*k*(k+2) + (4*k+6) := by
      rw [Nat.succ_eq_add_one]
      ring
    rw [he]
    change _ ≤ primeFactorSplice x
    omega

/-- One violation of the quadratic lower bound certifies eventual primality. -/
theorem reaches_iff_below_quadratic {n : ℕ} (hn : 2 ≤ n) :
    ReachesPrime n ↔ ∃ k : ℕ, primeFactorSplice^[k] n < n + 2*k*(k+2) := by
  constructor
  · rintro ⟨j,hj⟩
    let p := primeFactorSplice^[j] n
    refine ⟨p+1+j, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_fixed (primeFactorSplice_prime hj)]
    change p < n + 2*(p+1+j)*(p+1+j+2)
    nlinarith
  · rintro ⟨k,hk⟩
    exact ⟨k, by by_contra h; exact hk.not_ge (quadratic_growth hn k h)⟩

theorem target_iff_no_escape :
    target ↔ ¬ ∃ n : ℕ, 2 ≤ n ∧ ∀ k : ℕ, n + 2*k*(k+2) ≤ primeFactorSplice^[k] n := by
  constructor
  · rintro h ⟨n,hn,hg⟩
    obtain ⟨k,hk⟩ := (reaches_iff_below_quadratic hn).mp (h n hn)
    exact hk.not_ge (hg k)
  · intro h n hn
    apply (reaches_iff_below_quadratic hn).mpr
    by_contra! h'
    exact h ⟨n,hn,h'⟩

end OeisA37274
end

/-! ## Least -/
section
/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Definitions and targets adapted from FormalConjectures/OEIS/{34693,34694}.lean
and FormalConjecturesForMathlib/Analysis/SpecialFunctions/NthRoot.lean.
-/
-- import Mathlib.Data.Nat.Nth
-- import Mathlib.Data.Nat.GCD.BigOperators
-- import Mathlib.Data.Nat.Factorial.Basic
-- import Mathlib.NumberTheory.LSeries.PrimesInAP
-- import Mathlib.NumberTheory.PrimesCongruentOne
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- import Mathlib.Tactic.Linarith
-- import Mathlib.Tactic.NormNum
-- import Mathlib.Tactic.Positivity
-- import Mathlib.Tactic.Ring

namespace Real

noncomputable def nthRoot (n : ℕ) (r : ℝ) : ℝ :=
  if Even n then r ^ (n⁻¹ : ℝ) else SignType.sign r ^ n * abs r ^ (n⁻¹ : ℝ)

end Real

namespace OeisA34693

noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k ↦ (k * n + 1).Prime) 0

def target1 : Prop := ∀ {n : ℕ}, 1 < n → ∃ k < n, (n * k + 1).Prime

def target2 : Prop := ∀ {n : ℕ}, 0 < n → ∃ k : ℕ,
    k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime

theorem candidate {n : ℕ} (hn : 0 < n) : ∃ k, (k * n + 1).Prime := by
  obtain ⟨p,hp,_,he⟩ := Nat.exists_prime_gt_modEq_one 1 hn.ne'
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hp.pos).mp he.symm
  refine ⟨k, ?_⟩
  rwa [Nat.mul_comm k n, ← hk, Nat.sub_add_cancel hp.pos]

theorem least_spec {n : ℕ} (hn : 0 < n) : (n * a n + 1).Prime := by
  rw [Nat.mul_comm, a, Nat.nth_zero]
  exact Nat.sInf_mem (s := Set.ofPred (fun k : ℕ => (k * n + 1).Prime)) (candidate hn)

theorem least_le {n k : ℕ} (h : (n * k + 1).Prime) : a n ≤ k := by
  rw [a, Nat.nth_zero]
  exact Nat.sInf_le (s := Set.ofPred (fun j : ℕ => (j * n + 1).Prime))
    (show (k * n + 1).Prime by rwa [Nat.mul_comm])

theorem least_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  have h := (least_spec hn).two_le
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at h
  omega

theorem bound_iff {n : ℕ} (hn : 0 < n) :
    a n < n ↔ ∃ k < n, (n * k + 1).Prime := by
  refine ⟨fun h => ⟨a n,h,least_spec hn⟩, ?_⟩
  rintro ⟨k,hk,hp⟩
  exact (least_le hp).trans_lt hk

/-- Eliminate the real root and keep the strict bound, including n=1. -/
theorem root_bound_iff {n k : ℕ} (hk : 0 < k) :
    (k : ℝ) < 1 + (Real.nthRoot 4 n) ^ 3 ↔ (k-1)^4 < n^3 := by
  let x := Real.nthRoot 4 n
  have hx : x = (n : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) := by
    unfold x Real.nthRoot
    exact if_pos (by decide : Even 4)
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx4 : x^4 = (n : ℝ) := by
    rw [hx]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have h1 : (k : ℝ) < 1 + x ^ 3 ↔ ((k-1 : ℕ) : ℝ) < x^3 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    constructor <;> intro h <;> linarith
  rw [h1, ← pow_lt_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ ((k-1 : ℕ) : ℝ))
    (by positivity : 0 ≤ x^3) (by decide : (4 : ℕ) ≠ 0)]
  rw [← pow_mul, Nat.mul_comm 3 4, pow_mul, hx4]
  exact_mod_cast Iff.rfl

theorem stronger_iff {n : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n*k+1).Prime) ↔
      (a n-1)^4 < n^3 := by
  rw [← root_bound_iff (least_pos hn)]
  refine ⟨?_,fun h => ⟨a n,h,least_spec hn⟩⟩
  rintro ⟨k,hk,hp⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (least_le hp)) hk

theorem stronger_implies : target2 → target1 := by
  intro h n hn
  by_cases h4 : n < 4
  · have hh : n = 2 ∨ n = 3 := by omega
    rcases hh with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  rw [← bound_iff (show 0 < n by omega)]
  have hb := (stronger_iff (show 0 < n by omega)).mp (h (by omega))
  by_contra! hle
  have hc := Nat.pow_le_pow_left (Nat.sub_le_sub_right hle 1) 4
  have hge : n^3 ≤ (n-1)^4 := by
    obtain ⟨r,rfl⟩ : ∃ r, n = r+4 := ⟨n-4,by omega⟩
    rw [show r+4-1 = r+3 by omega]
    nlinarith only [Nat.zero_le r, Nat.zero_le (r^2), Nat.zero_le (r^3), Nat.zero_le (r^4)]
  exact hb.not_ge (hge.trans hc)

end OeisA34693

namespace OeisA34694

noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ n ∣ (p - 1)}

def target : Prop := ∀ n : ℕ, 1 < n → a n < n ^ 2

/-- Exact relation of the two independently defined minima. -/
theorem link {n : ℕ} (hn : 0 < n) : a n = n * OeisA34693.a n + 1 := by
  have hm : n * OeisA34693.a n + 1 ∈ {p : ℕ | Nat.Prime p ∧ n ∣ (p-1)} :=
    ⟨OeisA34693.least_spec hn,by simp⟩
  refine le_antisymm (Nat.sInf_le hm) ?_
  obtain ⟨hp,hd⟩ : (a n).Prime ∧ n ∣ (a n-1) :=
    Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ n ∣ (p-1)}) ⟨_,hm⟩
  obtain ⟨k,hk⟩ := hd
  have he : n*k+1 = a n := by rw [← hk, Nat.sub_add_cancel hp.pos]
  have hle := OeisA34693.least_le (show (n*k+1).Prime by rwa [he])
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left n hle) 1).trans_eq he

theorem bound_iff {n : ℕ} (hn : 1 < n) :
    a n < n^2 ↔ ∃ k < n, (n*k+1).Prime := by
  have hn0 : 0 < n := by omega
  rw [link hn0, pow_two, ← OeisA34693.bound_iff hn0]
  constructor
  · intro h
    exact lt_of_not_ge fun hle => (Nat.mul_le_mul_left n hle).not_gt (by omega)
  · intro h
    have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega

theorem targets_iff : target ↔ OeisA34693.target1 :=
  ⟨fun h _ hn => (bound_iff hn).mp (h _ hn), fun h _ hn => (bound_iff hn).mpr (h hn)⟩

theorem of_stronger (h : OeisA34693.target2) : target :=
  targets_iff.mpr (OeisA34693.stronger_implies h)

end OeisA34694

namespace OeisA34693

/-- Every prescribed positive minimum occurs on arbitrarily large multiples of q. -/
theorem prescribed_multiple {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (B : ℕ) :
    ∃ n > B, q ∣ n ∧ a n = m := by
  let t := q * m.factorial
  let D := ∏ j ∈ Finset.range m, (j*t + 1)
  have ht : 0 < t := Nat.mul_pos hq (Nat.factorial_pos m)
  have hD : 0 < D := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hct : (m*t+1).Coprime t := (Nat.coprime_mul_right_add_left 1 t m).mpr (by simp)
  have hcm : (m*t+1).Coprime m := (Nat.coprime_mul_left_add_left 1 m t).mpr (by simp)
  have hcD : (m*t+1).Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hd : m-j ∣ t := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) q
    have hc : (j*t+1).Coprime t := (Nat.coprime_mul_right_add_left 1 t j).mpr (by simp)
    rw [show m*t+1 = (m-j)*t+(j*t+1) by
      rw [← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hjm.le]]
    exact Nat.coprime_add_self_left.mpr
      (Nat.coprime_mul_iff_left.mpr ⟨(hc.of_dvd_right hd).symm,hc.symm⟩)
  have hcop : (m*t+1).Coprime (m*(t*D)) :=
    Nat.coprime_mul_iff_right.mpr ⟨hcm,Nat.coprime_mul_iff_right.mpr ⟨hct,hcD⟩⟩
  obtain ⟨p,hpgt,hp,hpe⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (m*(B+t)+1) (by positivity) hcop
  have hlt : m*t+1 < p :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left m (Nat.le_add_left t B)) 1).trans_lt hpgt
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hpe.symm
  let n := t + t*D*r
  have hen : m*n+1 = p := by
    rw [show m*n+1 = m*t+1 + m*(t*D)*r by unfold n; ring,← hr]
    omega
  have hn : B+t < n := by
    apply lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left m h
    omega
  have hdtn : t ∣ n := dvd_add dvd_rfl (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hqdt : q ∣ t := dvd_mul_right _ _
  refine ⟨n,by omega,hqdt.trans hdtn,le_antisymm (least_le (by rwa [Nat.mul_comm,hen])) ?_⟩
  by_contra! hj
  have hjp := least_pos (show 0 < n by omega)
  have hjD : a n*t+1 ∣ D :=
    Finset.dvd_prod_of_mem (fun j => j*t+1) (Finset.mem_range.mpr hj)
  have hc : a n*t+1 ∣ a n*n+1 := by
    rw [show a n*n+1 = (a n*t+1)+a n*(t*D*r) by unfold n; ring]
    exact dvd_add dvd_rfl
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hjD _) _) _)
  have hlo : 2 ≤ a n*t+1 := by have := Nat.mul_pos hjp ht; omega
  have hhi : a n*t+1 < a n*n+1 :=
    Nat.add_lt_add_right ((Nat.mul_lt_mul_left hjp).mpr (by omega : t < n)) 1
  exact Nat.not_prime_of_dvd_of_lt hc hlo hhi (by rw [Nat.mul_comm]; exact least_spec (by omega))

/-- All three inequalities hold simultaneously on such a subsequence. -/
theorem simultaneous {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (B : ℕ) :
    ∃ n > B, q ∣ n ∧ a n = m ∧ OeisA34694.a n < n^2 ∧
      (m : ℝ) < 1 + (Real.nthRoot 4 n)^3 := by
  obtain ⟨n,hn,hq',he⟩ := prescribed_multiple hm hq (B+m+(m-1)^4)
  have hp : 0 < n := by omega
  refine ⟨n,by omega,hq',he,?_,(root_bound_iff hm).mpr ?_⟩
  · rw [OeisA34694.bound_iff (by omega : 1 < n), ← bound_iff hp,he]
    omega
  · have hle : n ≤ n^3 := Nat.le_of_dvd (pow_pos hp 3) (dvd_pow_self _ (by decide : 3 ≠ 0))
    omega

end OeisA34693
end

/-! ## PiDigits -/
section
/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The definition of a and the two questions are from FormalConjectures/OEIS/11545.lean.
-/
-- import Mathlib.Analysis.Real.Pi.Bounds
-- import Mathlib.Analysis.Real.Pi.Irrational
-- import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- import Mathlib.Tactic.IntervalCases
-- import Mathlib.Tactic.Linarith
-- import Mathlib.Tactic.FieldSimp
-- import Mathlib.Tactic.LinearCombination
-- import Mathlib.Tactic.NormNum
-- import Mathlib.Tactic.Ring

namespace OeisA11545
open _root_.Real

open Int in
noncomputable def a (n : ℕ) : ℕ :=
  (floor (Real.pi * (10 : ℝ) ^ n.cast)).toNat

def target1 : Prop := ∀ n, ¬ IsSquare (a n)

def target2 : Prop :=
    ∀ n : ℕ, ¬ ∃ (k : ℤ),
      (Real.pi * (10 : ℝ) ^ n.cast < k.cast) ∧
      (k.cast < Real.pi / Real.arctan (1 / (10 : ℝ) ^ n.cast))

noncomputable def x (n : ℕ) := π * (10 : ℝ) ^ n

def Bad (n : ℕ) : Prop :=
  ∃ k : ℤ, x n < k ∧ (k : ℝ) < π / arctan (1 / (10 : ℝ)^n)

theorem target2_iff : target2 ↔ ∀ n, ¬ Bad n := by
  simp [target2, Bad, x]

theorem digit_bounds (n : ℕ) : (a n : ℝ) < x n ∧ x n < (a n : ℝ)+1 := by
  have he : a n = ⌊x n⌋₊ := by simp [a, x, Int.floor_toNat]
  have hi : Irrational (x n) := by
    simpa only [x, Nat.cast_pow, Nat.cast_ofNat] using
      irrational_pi.mul_natCast (show (10:ℕ)^n ≠ 0 by positivity)
  refine ⟨lt_of_le_of_ne ?_ (hi.ne_nat (a n)).symm, ?_⟩
  · rw [he]
    exact Nat.floor_le (by unfold x; positivity)
  · rw [he]
    exact Nat.lt_floor_add_one _

theorem x_step (n : ℕ) : x (n+2) = 100 * x n := by
  unfold x
  rw [pow_add]
  ring

/-- A simple rational majorant for the excess in the collision count. -/
theorem width {m : ℝ} (hm : 0 < m) :
    π / arctan (1 / m) < π * m + 2 / m := by
  have hpos : 0 < arctan (1/m) := arctan_pos.mpr (by positivity)
  have h := Real.sin_lt hpos
  rw [sin_arctan] at h
  have hs : √(1+(1/m)^2) ≤ 1+(1/m)^2/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg ((1/m)^2)]⟩
  calc
    π / arctan (1/m) < π / ((1/m) / √(1+(1/m)^2)) :=
      div_lt_div_of_pos_left pi_pos (by positivity) h
    _ = π*m * √(1+(1/m)^2) := by field_simp
    _ ≤ π*m * (1+(1/m)^2/2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ < π*m + 2/m := by
      field_simp
      linarith [pi_lt_four]

/-- A collision witness must be extremely close to the next integer. -/
theorem error_bound {n : ℕ} (hn : 3 ≤ n) (hb : Bad n) :
    ((a n : ℝ) + 1 - x n) * (10 : ℝ)^n < 2 ∧
    100 * ((a n : ℝ) + 1 - x n) < 1 := by
  obtain ⟨k,hk,hu⟩ := hb
  have hm : (1000:ℝ) ≤ 10^n := by
    exact le_trans (by norm_num : (1000:ℝ) ≤ 10^3)
      (pow_le_pow_right₀ (by norm_num) hn)
  have hc : (a n : ℤ) < k := by exact_mod_cast (digit_bounds n).1.trans hk
  have hl : (a n : ℝ) + 1 ≤ k := by exact_mod_cast (show (a n : ℤ)+1 ≤ k by omega)
  have hw : (a n : ℝ) + 1 < x n + 2/10^n :=
    hl.trans_lt (hu.trans (width (by positivity)))
  have he := (lt_div_iff₀ (by positivity : (0:ℝ) < 10^n)).mp
    (show (a n : ℝ)+1-x n < 2/10^n by linarith)
  exact ⟨he,by nlinarith [(digit_bounds n).2]⟩

/-- A bad interval forces the next two decimal digits to be 99. -/
theorem nines {n : ℕ} (hn : 3 ≤ n) (hb : Bad n) :
    a (n+2) + 1 = 100 * (a n+1) := by
  obtain ⟨hl,hu⟩ := digit_bounds (n+2)
  rw [x_step] at hl hu
  have h1 : a (n+2) < 100*(a n + 1) := by
    exact_mod_cast (show (a (n+2) : ℝ) < 100*((a n:ℝ)+1) by linarith [(digit_bounds n).2])
  have h2 : 100*(a n + 1) < a (n+2) + 2 := by
    exact_mod_cast (show 100*((a n:ℝ)+1) < (a (n+2):ℝ)+2 by
      linarith [(error_bound hn hb).2])
  omega

theorem nonsquare_after_bad {n : ℕ} (hn : 3 ≤ n) (hb : Bad n) :
    ¬ IsSquare (a (n+2)) := by
  rintro ⟨t,ht⟩
  have hz := nines hn hb
  rw [ht] at hz
  have hmod : t*t%4 = 3 := by omega
  rw [Nat.mul_mod] at hmod
  have hr : t%4 < 4 := Nat.mod_lt _ (by decide)
  generalize t%4 = u at hr hmod
  interval_cases u <;> norm_num at hmod

/-- Two squares separated by two digits can only differ by the factor 100. -/
theorem zeros {n : ℕ} (hn : 3 ≤ n) (h : IsSquare (a n)) (h' : IsSquare (a (n+2))) :
    a (n+2) = 100*a n := by
  have hm : (1000:ℝ) ≤ 10^n := le_trans (by norm_num : (1000:ℝ) ≤ 10^3)
    (pow_le_pow_right₀ (by norm_num) hn)
  obtain ⟨h1,h2⟩ := digit_bounds n
  obtain ⟨h3,h4⟩ := digit_bounds (n+2)
  rw [x_step] at h3 h4
  have hmin : 100 ≤ a n := by
    unfold x at h2
    exact_mod_cast (show (100:ℝ) ≤ a n by nlinarith [pi_gt_three])
  have hlo : 100*a n < a (n+2)+1 := by
    exact_mod_cast (show 100*(a n:ℝ) < (a (n+2):ℝ)+1 by linarith)
  have hhi : a (n+2) < 100*a n+100 := by
    exact_mod_cast (show (a (n+2):ℝ) < 100*(a n:ℝ)+100 by linarith)
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := h'
  rw [hs] at hmin
  rw [hs,ht] at hlo hhi
  rw [hs,ht]
  by_cases he : t ≤ 10*s
  · have hu := Nat.mul_le_mul he he
    nlinarith
  · have hs' : 10 ≤ s := by
      by_contra! hu
      have hk : s ≤ 9 := by omega
      nlinarith [Nat.mul_le_mul hk hk]
    have hl : 10*s+1 ≤ t := by omega
    nlinarith [Nat.mul_le_mul hl hl]

private theorem no_growth (d : ℕ → ℝ) (h0 : 0 < d 0)
    (hb : ∀ i, d i < 1) (hs : ∀ i, d (i+1) = 100*d i) : False := by
  have he (i : ℕ) : d i = 100^i*d 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [hs, ih, pow_succ]; ring
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1 / d 0) (by norm_num : (1:ℝ) < 100)
  have h := (div_lt_iff₀ h0).mp hi
  rw [← he] at h
  exact (hb i).not_ge h.le

/-- Every parity class contains arbitrarily late simultaneous successes. -/
theorem simultaneous {N : ℕ} (hN : 3 ≤ N) :
    ∃ i : ℕ, ¬ IsSquare (a (N+2*i)) ∧ ¬ Bad (N+2*i) := by
  by_contra! hc
  by_cases he : ∃ i : ℕ, Bad (N+2*i)
  · obtain ⟨j,hj⟩ := he
    let M := N+2*j
    have hM : 3 ≤ M := by unfold M; omega
    have hb (i : ℕ) : Bad (M+2*i) := by
      induction i with
      | zero => simpa only [mul_zero, add_zero] using hj
      | succ i ih =>
        have hns := nonsquare_after_bad (show 3 ≤ M+2*i by omega) ih
        have eq : M+2*(i+1) = N+2*(j+i+1) := by unfold M; omega
        rw [eq]
        apply hc
        rw [show N+2*(j+i+1) = M+2*i+2 by unfold M; omega]
        exact hns
    refine no_growth (fun i => (a (M+2*i):ℝ)+1-x (M+2*i)) ?_ ?_ ?_
    · exact sub_pos.mpr (digit_bounds _).2
    · intro i
      linarith [(digit_bounds (M+2*i)).1]
    · intro i
      rw [show M+2*(i+1) = M+2*i+2 by omega, x_step]
      have eq : (a (M+2*i+2):ℝ)+1 = 100*((a (M+2*i):ℝ)+1) := by
        exact_mod_cast nines (n := M+2*i) (by omega) (hb i)
      linarith
  · have hs (i : ℕ) : IsSquare (a (N+2*i)) := by
      by_contra h
      exact he ⟨i,hc i h⟩
    refine no_growth (fun i => x (N+2*i)-(a (N+2*i):ℝ)) ?_ ?_ ?_
    · exact sub_pos.mpr (digit_bounds _).1
    · intro i
      linarith [(digit_bounds (N+2*i)).2]
    · intro i
      have ht := hs (i+1)
      rw [show N+2*(i+1) = N+2*i+2 by omega] at ht ⊢
      rw [x_step, zeros (by omega) (hs i) ht]
      push_cast
      ring

/-- A pointwise version of the Diophantine input sufficient for the collision problem.
The hypothesis is equivalent to |π - k/m| > m^(-3/2) for m = 10^n. -/
theorem no_bad_of_separated {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k : ℤ, 1 < ((k : ℝ) - x n)^2 * (10 : ℝ)^n) : ¬ Bad n := by
  rintro ⟨k,hk,hu⟩
  have hm : (10 : ℝ) ≤ 10^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hn
  have hw : (k:ℝ) < x n + 2 / 10^n := hu.trans (width (by positivity))
  have hs := (lt_div_iff₀ (by positivity : (0:ℝ) < 10^n)).mp
    (show (k:ℝ) - x n < 2 / 10^n by linarith)
  have hs' := mul_self_lt_mul_self (mul_nonneg (sub_nonneg.mpr hk.le) (by positivity : (0:ℝ) ≤ 10^n)) hs
  have ht := mul_lt_mul_of_pos_right (h k) (by positivity : (0:ℝ) < 10^n)
  nlinarith

end OeisA11545
end

/-! ## Asymptotic -/
section
/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The targets are adapted from FormalConjectures/OEIS/34693.lean.
-/
-- import OEIS.Least
-- import Mathlib.Analysis.Asymptotics.Defs
-- import Mathlib.Analysis.SpecialFunctions.Log.Basic
-- import Mathlib.Order.Filter.IsBounded
-- import Mathlib.NumberTheory.Primorial
-- import Mathlib.FieldTheory.Finite.Basic

namespace OeisA34693

open Filter Asymptotics

def target3 : Prop :=
  (fun n ↦ (a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n))

def target4 : Prop :=
  ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n)))

noncomputable def scale (x : ℝ) : ℝ := Real.log x * Real.log (Real.log x)

private theorem log_large : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (eventually_gt_atTop (1 : ℝ))

private theorem scale_pos {x : ℝ} (h : 1 < Real.log x) : 0 < scale x :=
  mul_pos (lt_trans zero_lt_one h) (Real.log_pos h)

theorem target3_iff_eventually : target3 ↔
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ C * scale n := by
  unfold target3
  rw [Asymptotics.isBigO_iff]
  apply exists_congr
  intro C
  apply Filter.eventually_congr
  filter_upwards [log_large] with n hn
  change ‖(a n : ℝ)‖ ≤ C * ‖scale n‖ ↔ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (scale_pos hn).le]

/-- Totalized real division at the finitely many exceptional inputs has no effect. -/
theorem target3_iff_bounded : target3 ↔
    BddAbove (Set.range fun n : ℕ ↦ (a n : ℝ) / scale n) := by
  rw [target3_iff_eventually]
  constructor
  · rintro ⟨C, hC⟩
    apply Filter.IsBoundedUnder.bddAbove_range
    apply Filter.isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [hC, log_large] with n hc hn
    exact (div_le_iff₀ (scale_pos hn)).mpr hc
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [log_large] with n hn
    exact (div_le_iff₀ (scale_pos hn)).mp (hC (Set.mem_range_self n))

theorem target4_iff_not_target3 : target4 ↔ ¬target3 :=
  not_congr target3_iff_bounded.symm

theorem target4_iff_arbitrarily_large : target4 ↔
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C * scale n < (a n : ℝ) := by
  rw [target4_iff_not_target3, target3_iff_eventually]
  simp only [eventually_atTop]
  push Not
  rfl

/-- At an inverse of r modulo m, the first successful index lands on a unit shifted by r. -/
theorem shifted_coprime {m r n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    (hi : n * r ≡ 1 [MOD m]) : (r + a n).Coprime m := by
  have hpr := least_spec (hm.trans_le hn)
  have hpos := least_pos (hm.trans_le hn)
  have hlt : m < n * a n + 1 := Nat.lt_succ_of_le (hn.trans (Nat.le_mul_of_pos_right _ hpos))
  have hc : (n * a n + 1).Coprime m :=
    hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hlt)
  have he : n * (r + a n) ≡ n * a n + 1 [MOD m] := by
    rw [mul_add, add_comm (n * r)]
    exact hi.add_left _
  have hcm : (n * (r + a n)).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, he.gcd_eq]
    exact hc.gcd_eq_one
  exact hcm.of_dvd_left (dvd_mul_left _ _)

/-- A block of length B without a unit, immediately after a unit modulo m. -/
def Block (m r B : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ B → ¬ (r + k).Coprime m

/-- Transfer a Jacobsthal gap to a lower bound with explicit control of the input. -/
theorem block_transfer {m r B : ℕ} (hm : 0 < m) (hr : r.Coprime m) (hb : Block m r B) :
    ∃ n : ℕ, m ≤ n ∧ n < 2 * m ∧ B < a n := by
  let t := r ^ (m.totient - 1)
  let n := m + t % m
  have hn : m ≤ n := Nat.le_add_right _ _
  have ht : n ≡ t [MOD m] := by
    unfold n
    exact (show m + t % m ≡ t % m [MOD m] by simp [Nat.ModEq]).trans (Nat.mod_modEq _ _)
  have hi : n * r ≡ 1 [MOD m] := by
    apply (ht.mul_right r).trans
    unfold t
    rw [← pow_succ, Nat.sub_add_cancel (Nat.totient_pos.mpr hm)]
    exact Nat.ModEq.pow_totient hr
  have hlt : n < 2 * m := by
    rw [two_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt t hm) m
  refine ⟨n, hn, hlt, ?_⟩
  exact lt_of_not_ge fun h ↦ hb _ (least_pos (hm.trans_le hn)) h (shifted_coprime hm hn hi)

/-- The proposed upper bound would bound every such gap for all large moduli. -/
theorem target3_bounds_blocks (h : target3) :
    ∃ (C : ℝ) (M : ℕ), ∀ m ≥ M, ∀ r B : ℕ, r.Coprime m → Block m r B →
      (B : ℝ) < C * scale ((2 * m : ℕ) : ℝ) := by
  obtain ⟨c, hc⟩ := target3_iff_eventually.mp h
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.and log_large)
  refine ⟨max c 0, M + 1, ?_⟩
  intro m hm r B hr hb
  obtain ⟨n, hn, hlt, ha⟩ := block_transfer (by omega : 0 < m) hr hb
  obtain ⟨hc', hlog⟩ := hM n (by omega)
  have hx : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := Real.log_le_log hx (show (n : ℝ) ≤ ((2 * m : ℕ) : ℝ) by exact_mod_cast hlt.le)
  have hp := lt_trans zero_lt_one hlog
  have hs : scale n ≤ scale ((2 * m : ℕ) : ℝ) :=
    mul_le_mul hl (Real.log_le_log hp hl) (Real.log_pos hlog).le (hp.le.trans hl)
  exact lt_of_lt_of_le (by exact_mod_cast ha : (B : ℝ) < a n)
    (hc'.trans (mul_le_mul (le_max_left _ _) hs (scale_pos hlog).le (le_max_right _ _)))

/-- The elementary family n = y# + 1 already forces all k below y to fail. -/
theorem primorial_lower (y : ℕ) : y ≤ a (primorial y + 1) := by
  let m := primorial y
  have hm := primorial_pos y
  have hc := shifted_coprime (n := m + 1) (r := 1) hm (Nat.le_succ m) (by simp [Nat.ModEq, m])
  have hpos : 0 < a (m + 1) := least_pos (Nat.succ_pos m)
  have hone : 1 < 1 + a (m + 1) := Nat.lt_add_of_pos_right hpos
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hone.ne'
  have hl := Nat.le_of_dvd (by omega : 0 < 1 + a (m + 1)) hd
  have he : ¬ p ∣ primorial y := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
  have : ¬ p ≤ y := fun h ↦ he (hp.dvd_primorial_iff.mpr h)
  change y ≤ a (m + 1)
  omega

theorem frequent_log_lower (N : ℕ) :
    ∃ n > N, Real.log (n : ℝ) ≤ (a n : ℝ) * Real.log 4 := by
  let y := N + 3
  have hy : primorial y + 1 ≤ 4 ^ y := primorial_lt_four_pow y (by omega)
  refine ⟨primorial y + 1, ?_, ?_⟩
  · have : y ≤ primorial y := le_primorial_self
    omega
  calc
    _ ≤ Real.log ((4 : ℝ) ^ y) := Real.log_le_log (by positivity) (by exact_mod_cast hy)
    _ = (y : ℝ) * Real.log 4 := Real.log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast primorial_lower y)
      (Real.log_nonneg (by norm_num))

end OeisA34693
end

/-! ## Audit of questions and results -/
#print OeisA17666.target
#print OeisA24356.target
#print OeisA37274.target
#print OeisA34693.target1
#print OeisA34693.target2
#print OeisA34694.target
#print OeisA11545.target1
#print OeisA11545.target2
#print OeisA34693.target3
#print OeisA34693.target4

#check OeisA17666.one_practical
#print axioms OeisA17666.one_practical
#check OeisA17666.term_le_sum
#print axioms OeisA17666.term_le_sum
#check OeisA17666.cover_prefix
#print axioms OeisA17666.cover_prefix
#check OeisA17666.full_coverage
#print axioms OeisA17666.full_coverage
#check OeisA17666.extend
#print axioms OeisA17666.extend
#check OeisA17666.odd_not_practical
#print axioms OeisA17666.odd_not_practical
#check OeisA17666.factor_denominator
#print axioms OeisA17666.factor_denominator
#check OeisA17666.obstruction_of_practical_divisor
#print axioms OeisA17666.obstruction_of_practical_divisor
#check OeisA17666.obstruction
#print axioms OeisA17666.obstruction
#check OeisA17666.target_iff_no_odd_multiperfect
#print axioms OeisA17666.target_iff_no_odd_multiperfect
#check OeisA17666.not_squarefree_obstruction
#print axioms OeisA17666.not_squarefree_obstruction
#check OeisA17666.of_squarefree_gcd
#print axioms OeisA17666.of_squarefree_gcd
#check OeisA17666.of_small_quotient
#print axioms OeisA17666.of_small_quotient
#check OeisA17666.of_small_gcd
#print axioms OeisA17666.of_small_gcd
#check OeisA17666.of_small_odd_part
#print axioms OeisA17666.of_small_odd_part
#check OeisA24356.a_4
#print axioms OeisA24356.a_4
#check OeisA24356.window
#print axioms OeisA24356.window
#check OeisA24356.support_point
#print axioms OeisA24356.support_point
#check OeisA24356.support_outside
#print axioms OeisA24356.support_outside
#check OeisA24356.first_failure
#print axioms OeisA24356.first_failure
#check OeisA24356.recurrence_of_last
#print axioms OeisA24356.recurrence_of_last
#check OeisA24356.isolated_zero
#print axioms OeisA24356.isolated_zero
#check OeisA24356.later_unit
#print axioms OeisA24356.later_unit
#check OeisA24356.later_nonzero_mod
#print axioms OeisA24356.later_nonzero_mod
#check OeisA24356.infinitely_many_nonzero
#print axioms OeisA24356.infinitely_many_nonzero
#check OeisA37274.primeFactorSplice_prime
#print axioms OeisA37274.primeFactorSplice_prime
#check OeisA37274.prime_digit_slack
#print axioms OeisA37274.prime_digit_slack
#check OeisA37274.prod_le_append
#print axioms OeisA37274.prod_le_append
#check OeisA37274.splice_gap
#print axioms OeisA37274.splice_gap
#check OeisA37274.gap_of_three_factors
#print axioms OeisA37274.gap_of_three_factors
#check OeisA37274.gap_coefficient
#print axioms OeisA37274.gap_coefficient
#check OeisA37274.splice_gt
#print axioms OeisA37274.splice_gt
#check OeisA37274.quadratic_growth
#print axioms OeisA37274.quadratic_growth
#check OeisA37274.reaches_iff_below_quadratic
#print axioms OeisA37274.reaches_iff_below_quadratic
#check OeisA37274.target_iff_no_escape
#print axioms OeisA37274.target_iff_no_escape
#check OeisA34693.candidate
#print axioms OeisA34693.candidate
#check OeisA34693.least_spec
#print axioms OeisA34693.least_spec
#check OeisA34693.least_le
#print axioms OeisA34693.least_le
#check OeisA34693.least_pos
#print axioms OeisA34693.least_pos
#check OeisA34693.bound_iff
#print axioms OeisA34693.bound_iff
#check OeisA34693.root_bound_iff
#print axioms OeisA34693.root_bound_iff
#check OeisA34693.stronger_iff
#print axioms OeisA34693.stronger_iff
#check OeisA34693.stronger_implies
#print axioms OeisA34693.stronger_implies
#check OeisA34694.link
#print axioms OeisA34694.link
#check OeisA34694.bound_iff
#print axioms OeisA34694.bound_iff
#check OeisA34694.targets_iff
#print axioms OeisA34694.targets_iff
#check OeisA34694.of_stronger
#print axioms OeisA34694.of_stronger
#check OeisA34693.prescribed_multiple
#print axioms OeisA34693.prescribed_multiple
#check OeisA34693.simultaneous
#print axioms OeisA34693.simultaneous
#check OeisA11545.target2_iff
#print axioms OeisA11545.target2_iff
#check OeisA11545.digit_bounds
#print axioms OeisA11545.digit_bounds
#check OeisA11545.x_step
#print axioms OeisA11545.x_step
#check OeisA11545.width
#print axioms OeisA11545.width
#check OeisA11545.error_bound
#print axioms OeisA11545.error_bound
#check OeisA11545.nines
#print axioms OeisA11545.nines
#check OeisA11545.nonsquare_after_bad
#print axioms OeisA11545.nonsquare_after_bad
#check OeisA11545.zeros
#print axioms OeisA11545.zeros
#check OeisA11545.no_growth
#print axioms OeisA11545.no_growth
#check OeisA11545.simultaneous
#print axioms OeisA11545.simultaneous
#check OeisA11545.no_bad_of_separated
#print axioms OeisA11545.no_bad_of_separated
#check OeisA34693.log_large
#print axioms OeisA34693.log_large
#check OeisA34693.scale_pos
#print axioms OeisA34693.scale_pos
#check OeisA34693.target3_iff_eventually
#print axioms OeisA34693.target3_iff_eventually
#check OeisA34693.target3_iff_bounded
#print axioms OeisA34693.target3_iff_bounded
#check OeisA34693.target4_iff_not_target3
#print axioms OeisA34693.target4_iff_not_target3
#check OeisA34693.target4_iff_arbitrarily_large
#print axioms OeisA34693.target4_iff_arbitrarily_large
#check OeisA34693.shifted_coprime
#print axioms OeisA34693.shifted_coprime
#check OeisA34693.block_transfer
#print axioms OeisA34693.block_transfer
#check OeisA34693.target3_bounds_blocks
#print axioms OeisA34693.target3_bounds_blocks
#check OeisA34693.primorial_lower
#print axioms OeisA34693.primorial_lower
#check OeisA34693.frequent_log_lower
#print axioms OeisA34693.frequent_log_lower
