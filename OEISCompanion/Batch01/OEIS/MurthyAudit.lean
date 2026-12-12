import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# An obstruction to the counting step in a proposed proof of Murthy's conjecture

See P. Niu and J. Zhang, On Two Conjectures of A. Murthy (2024),
https://doi.org/10.13140/RG.2.2.16430.11848, Section 3, equation (3.2).
At n = 1002, the candidate sum counts a prime twice, whereas the
prime-counting function counts each prime once. We use cardinalities of
the corresponding finite sets and the paper's convention of counting
odd primes. The obstruction concerns the proposed proof only.
-/

namespace MurthyAudit

/-- All odd primes up to D = n² − 1. -/
def allPrimes : Finset ℕ := (Finset.Icc 3 (1002 ^ 2 - 1)).filter Nat.Prime

/-- The odd prime indices in the even case of Section 3. -/
def indices : Finset ℕ := (Finset.Icc 3 (1002 - 3)).filter Nat.Prime

def candidate (p : ℕ) : ℕ := (p + 1) * (1002 - p - 1) - 1

/-- Each position with a prime value contributes one to the second sum. -/
def successful : Finset ℕ := indices.filter (fun p => (candidate p).Prime)

/-- The remaining odd primes contribute once to the third sum. -/
def remainder : Finset ℕ := allPrimes \ (indices ∪ successful.image candidate)

theorem collision : 59 ∈ successful ∧ 941 ∈ successful ∧
    candidate 59 = 56519 ∧ candidate 941 = 56519 := by
  have hp : Nat.Prime 56519 := by norm_num
  have h₁ : candidate 59 = 56519 := by decide
  have h₂ : candidate 941 = 56519 := by decide
  refine ⟨Finset.mem_filter.mpr ⟨?_, by rw [h₁]; exact hp⟩,
    Finset.mem_filter.mpr ⟨?_, by rw [h₂]; exact hp⟩, h₁, h₂⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by decide), by decide +kernel⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by decide), by decide +kernel⟩

/-- The preprint uses its identity only in the nonempty remainder case. -/
theorem nonempty_remainder : 1009 ∈ remainder := by
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by decide), by decide +kernel⟩
  · intro h
    rcases Finset.mem_union.mp h with he | he
    · have := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
      omega
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp he
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hx : 1002 - p - 1 + (p + 1) = 1002 := by omega
    have hprod : 2000 ≤ (p+1) * (1002 - p - 1) := by
      have h := Nat.mul_le_mul_right (1002 - p - 1 - 2) (by omega : 2 ≤ p + 1)
      have h' := congrArg (fun k : ℕ => (p+1)*k)
        (Nat.sub_add_cancel (by omega : 2 ≤ 1002 - p - 1))
      have h'' : 1002 - p - 1 - 2 + 2 = 1002 - p - 1 := by omega
      linarith only [hx, h, h', h'']
    unfold candidate at heq
    omega

private theorem overcount {A B C : Finset ℕ} {f : ℕ → ℕ}
    (hne : ¬ Set.InjOn f C) :
    A.card < B.card + C.card + (A \ (B ∪ C.image f)).card := by
  have hlt : (C.image f).card < C.card :=
    lt_of_le_of_ne Finset.card_image_le (fun h => hne (Finset.card_image_iff.mp h))
  have hu := Finset.card_union_le B (C.image f)
  have he := Finset.card_sdiff_add_card A (B ∪ C.image f)
  have hle : A.card ≤ (A ∪ (B ∪ C.image f)).card :=
    Finset.card_le_card (fun _ h => Finset.mem_union.mpr (Or.inl h))
  omega

private theorem not_injective : ¬ Set.InjOn candidate (↑successful : Set ℕ) := by
  intro h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := collision
  exact (by decide : (59 : ℕ) ≠ 941) (h h₁ h₂ (h₃.trans h₄.symm))

/-- With δ(N)=1, the right side of (3.2) is strictly smaller than the left.
The argument is independent of how the finite universe of odd primes is enumerated. -/
theorem strict_overcount (U : Finset ℕ) :
    U.card < indices.card + successful.card + (U \ (indices ∪ successful.image candidate)).card :=
  overcount (A := U) (B := indices) (C := successful) (f := candidate) not_injective

#print axioms collision
#print axioms nonempty_remainder
#print axioms strict_overcount

end MurthyAudit
