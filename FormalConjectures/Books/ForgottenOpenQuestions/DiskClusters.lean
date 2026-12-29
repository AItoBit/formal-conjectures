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
# The shortest string around equal disks

Question 3 asks about the perimeter of the convex hull of equal disks.
For six disks of diameter one, the proposed minimum comes from placing one center
at the center of a regular hexagon of side one and the other five at five of its vertices.

*References:*
- F. Alderliefste (coord.), *Forgotten open questions*,
  [p. 8, questions 3.1–3.3](https://hexagonmath.org/pdf/2612.07480v1#page=8).
- J. Ayala Hoffmann and F. Henry Vilaxa,
  [Intrinsic Geometry of Hard Disk Clusters](https://arxiv.org/abs/2608.06513),
  [Theorem 6.1](https://arxiv.org/pdf/2608.06513#page=19), for five disks of radius one.
-/

@[expose] public section

open scoped MeasureTheory ENNReal

namespace DiskClusters

/-- Attainable perimeters for $n$ closed disks of diameter one with disjoint interiors.
Measure the boundary of the hull of the disks, including when the centers are collinear. -/
def perimeters (n : ℕ) : Set ℝ≥0∞ :=
  {L | ∃ c : Fin n → EuclideanSpace ℝ (Fin 2),
    (∀ i j, i ≠ j → 1 ≤ dist (c i) (c j)) ∧
    μH[1] (frontier (convexHull ℝ (⋃ i, Metric.closedBall (c i) (1 / 2)))) = L}

/-- Question 3.1. Is the minimum perimeter for six disks $\pi + 4 + \sqrt{3}$? -/
@[category research open, question, AMS 52]
theorem six_disks : IsLeast (perimeters 6) (ENNReal.ofReal (Real.pi + 4 + Real.sqrt 3)) := by
  sorry

/-- Question 3.2 for $k = 2$. Is the hexagonal arrangement optimal among all
arrangements of nineteen disks, including those off the triangular lattice? -/
@[category research open, question, AMS 52]
theorem nineteen_disks : IsLeast (perimeters 19) (ENNReal.ofReal (Real.pi + 12)) := by
  sorry

/-- Question 3.2 for $k = 3$. Is the hexagonal arrangement optimal among all
arrangements of thirty-seven disks? -/
@[category research open, question, AMS 52]
theorem thirty_seven_disks : IsLeast (perimeters 37) (ENNReal.ofReal (Real.pi + 18)) := by
  sorry

/-- The minimum perimeter for the smaller of Qin's two bundles. -/
noncomputable def bundle_127.answer : ℝ := sorry

/-- Question 3.3. What is the minimum perimeter for $127$ disks? -/
@[category research open, question value, AMS 52]
theorem bundle_127 : IsLeast (perimeters 127) (ENNReal.ofReal bundle_127.answer) := by
  sorry

/-- The minimum perimeter for the larger of Qin's two bundles. -/
noncomputable def bundle_169.answer : ℝ := sorry

/-- Question 3.3. What is the minimum perimeter for $169$ disks? -/
@[category research open, question value, AMS 52]
theorem bundle_169 : IsLeast (perimeters 169) (ENNReal.ofReal bundle_169.answer) := by
  sorry

end DiskClusters
