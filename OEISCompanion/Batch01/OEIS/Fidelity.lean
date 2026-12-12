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

import OEIS.Murthy
import OEIS.Product
import OEIS.Riesel
import OEIS.A087207
import OEIS.Record4
import OEIS.Intervals
import OEIS.RoughComposites
import OEIS.CatalanFactors

/-!
The sequence definitions below are taken from google-deepmind/formal-conjectures,
FormalConjectures/OEIS, revision 9c07ad104a66d835e6318480010d5c17f940adec.
Each original theorem's arguments are universally closed and its proposition
is recorded without a proof. The checks below compare functions and propositions
by definitional equality except for A007013, where two separately compiled
recursions are compared by induction. They do not prove the questions themselves.
-/

-- OEIS/109908.lean, line 61, blob 8af5b81bf20ab3eabfac4fd3d0ca40e63ef691b5
namespace Pinned.A109908

def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.sup id

def target : Prop :=
  ∀ n > 3, a n > 0

theorem same_sequence : OeisA109908.a = a := rfl

theorem same_question : OeisA109908.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A109908

-- OEIS/109909.lean, line 61, blob 1ed331b40232f9bf852f80185300953dd44465a0
namespace Pinned.A109909

def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.card

def target : Prop :=
  ∀ n > 3, a n > 0

theorem same_sequence : OeisA109909.a = a := rfl

theorem same_question : OeisA109909.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A109909

-- OEIS/78729.lean, line 101, blob 9816603dbcfe92a9c9a473dd60a850777020bb8d
namespace Pinned.A78729

open Classical in
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k, 0 < k ∧ (∏ i ∈ Finset.range n, (k + i + 1) + 1).Prime then
    Nat.find h
  else
    0

def target : Prop :=
  ∀ n : ℕ, 0 < n → (a n = 0 ↔ n = 4)

theorem same_sequence : OeisA78729.a = a := rfl

theorem same_question : OeisA78729.target ↔ target := Iff.rfl

open Classical in
/-- The final one is added after multiplying all the factors. -/
theorem product_parsing (n : ℕ) :
    OeisA78729.a n =
      if h : ∃ k : ℕ, 0 < k ∧ ((∏ i ∈ Finset.range n, (k + i + 1)) + 1).Prime then
        Nat.find h
      else 0 := rfl

#print axioms same_sequence
#print axioms same_question
#print axioms product_parsing

end Pinned.A78729

-- OEIS/108129.lean, line 73, blob e20c6d23ea4041e9ee29a9890b26f01e5aa02e6c
namespace Pinned.A108129

open Nat

open Classical in
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0
  -- Use classical choice to find the minimum, or return -1 if no such prime exists.
  else if h : ∃ m, m ≠ 0 ∧ ((2 * n - 1) * 2 ^ m - 1).Prime then
    Nat.find h
  else
    -1

def target : Prop :=
  a 254602 = -1 ∧ (∀ n : ℕ, 1 ≤ n ∧ n < 254602 → a n ≠ -1)

theorem same_sequence : OeisA108129.a = a := rfl

theorem same_question : OeisA108129.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A108129

-- OEIS/87207.lean, line 65, blob acf0f04a08d75127b1bd62be37e666ca1bbd249e
namespace Pinned.A87207

def a (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.factorization n).support, 2 ^ (Nat.primeCounting p - 1)

def target : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, (a^[k]) n = 0

theorem same_sequence : OeisA87207.a = a := rfl

theorem same_question : OeisA87207.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A87207

-- OEIS/4290.lean, line 129, blob 6f8053f11318bcf749c08374408c1e9ed0587255
namespace Pinned.A4290

noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 }

def target : Prop :=
  ∀ k : ℕ, ∀ n < 10 ^ k - 1, a n < a (10 ^ k - 1)

theorem same_sequence : OeisA4290.a = a := rfl

theorem same_question : OeisA4290.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A4290

-- OEIS/110835.lean, line 111, blob db8111b6992e0c31c140538ebe449128ed8de872
namespace Pinned.A110835

open Nat Set

noncomputable def a (n : ℕ) : ℕ :=
  let IsPrimeFreeInterval (m : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1))
  let s : Set ℕ := {m : ℕ | m > 0 ∧ IsPrimeFreeInterval m}
  sInf s

def target : Prop :=
  ∀ n > 0, a n ≥ n

theorem same_sequence : OeisA110835.a = a := rfl

theorem same_question : OeisA110835.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A110835

-- OEIS/119563.lean, line 59, blob 15f0410f29029725f8425609ad3578bc1337c834
namespace Pinned.A119563

def a (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 2 ^ n - 1

def target : Prop :=
  Set.Infinite {n : ℕ | (a n).Prime}

theorem same_sequence : OeisA119563.a = a := rfl

theorem same_question : OeisA119563.target ↔ target := Iff.rfl
#print axioms same_sequence
#print axioms same_question

end Pinned.A119563

-- OEIS/7013.lean, line 58, blob 6d796d4ab5897909d1bc8c37d62d792a372b7b36
namespace Pinned.A7013

def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | n + 1 => 2 ^ a n - 1

def target : Prop :=
  ∀ n : ℕ, (a n).Prime

theorem same_sequence : OeisA7013.a = a := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [OeisA7013.a, a, ih]

theorem same_question : OeisA7013.target ↔ target := by
  unfold OeisA7013.target target
  rw [same_sequence]
#print axioms same_sequence
#print axioms same_question

end Pinned.A7013
