import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.PrimeCounting

/- Independent signatures of the two partial results. -/
namespace BatchSpec

def firstIndex : Prop :=
  ∀ r N : ℕ, 1 ≤ r → ∃ n : ℕ, N < n ∧ 3 < n ∧
    (1 ≤ r ∧ 2*r ≤ n ∧ (r*(n-r)-1).Prime ∧
      ∀ j : ℕ, 1 ≤ j → j < r → ¬ (j*(n-j)-1).Prime)

def code (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.factorization n).support, 2 ^ (Nat.primeCounting p - 1)

def corrected : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((∃ k : ℕ, (code^[k]) n = 0) ↔
    ∃ t : ℕ, IsPrimePow ((code^[t]) n))

end BatchSpec
