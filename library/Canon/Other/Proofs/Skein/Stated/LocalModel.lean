import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local models of the boundary relations of stated skein algebras

They live in the half `0 ≤ x₀` of the open cube, whose face `x₀ = 0` lies over a boundary edge.
The induced orientation of that edge is the direction of decreasing `x₁`, the surface being on
its left, so an end with smaller `x₁` comes later on the edge. In all models the later end is the
higher one.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein

/-- The half cube in which the boundary models are compared. -/
def halfBox : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 ≤ p 0 ∧ ∀ i, |p i| < 1}

/-- The projection of space to the plane of its first two coordinates. -/
def planePoint (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[p 0, p 1]

/-- The projection of space to the closed half plane; it is used on points with `0 ≤ x₀` only. -/
def halfPlanePoint (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 :=
  ⟨!₂[max (p 0) 0, p 1], by simp⟩

/-- The model of a cap: a half circle over the edge, linear in height from its higher end to its
lower end. -/
def capModel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1 / 4 ∧ p 2 = -(p 1) / 2}

/-- The higher end of the cap model, the later one on the edge. -/
def capHighEnd : EuclideanSpace ℝ (Fin 3) := !₂[0, -1 / 2, 1 / 4]

/-- The lower end of the cap model, the earlier one on the edge. -/
def capLowEnd : EuclideanSpace ℝ (Fin 3) := !₂[0, 1 / 2, -1 / 4]

/-- The model of two strands that meet the edge, in the plane `x₂ = -x₁`. -/
def strandsModel : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 1 ^ 2 = 1 / 16 ∧ p 2 = -(p 1)}

/-- The higher end of the strands model, the later one on the edge. -/
def strandHighEnd : EuclideanSpace ℝ (Fin 3) := !₂[0, -1 / 4, 1 / 4]

/-- The lower end of the strands model, the earlier one on the edge. -/
def strandLowEnd : EuclideanSpace ℝ (Fin 3) := !₂[0, 1 / 4, -1 / 4]

/-- The width of a turnback as a function of a parameter along it: it vanishes at `0` and is
`-1/4` up to `-1` and `1/4` from `1` on. -/
def turnWidth (v : ℝ) : ℝ := (2 * Real.smoothTransition ((v + 1) / 2) - 1) / 4

/-- The model of a turnback: the two strands, joined to each other short of the edge by a curve
that reaches `x₀ = 1/2`. Only its part in the box is used. -/
def turnbackModel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ θ : ℝ, p 0 = 1 - Real.cos θ / 2 ∧ p 1 = turnWidth (2 * Real.sin θ) ∧ p 2 = -(p 1)}

lemma turnWidth_of_le {v : ℝ} (h : v ≤ -1) : turnWidth v = -(1 / 4) := by
  rw [turnWidth, Real.smoothTransition.zero_of_nonpos (show (v + 1) / 2 ≤ 0 by linarith)]
  norm_num

lemma turnWidth_of_ge {v : ℝ} (h : 1 ≤ v) : turnWidth v = 1 / 4 := by
  rw [turnWidth, Real.smoothTransition.one_of_one_le (show 1 ≤ (v + 1) / 2 by linarith)]
  norm_num

/-- The turnback does not reach the edge. -/
lemma le_of_mem_turnbackModel {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ turnbackModel) :
    1 / 2 ≤ p 0 := by
  obtain ⟨θ, h0, -, -⟩ := h
  linarith [Real.cos_le_one θ]

end Canon.Skein
