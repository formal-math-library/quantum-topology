import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# The arcs of the smoothing models as graphs

Seen along the diagonals each arc of a smoothing model is the graph of one smooth positive
function or of its negative, which is the absolute value away from the middle.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Skein

/-- The width is at least the distance from the middle. -/
lemma abs_le_smoothingWidth (s : ℝ) : |s| ≤ smoothingWidth s :=
  Real.abs_le_sqrt (by linarith [bend_nonneg (s ^ 2)])

/-- The width is at most the distance from the middle plus one half. -/
lemma smoothingWidth_le_abs_add (s : ℝ) : smoothingWidth s ≤ |s| + 1 / 2 := by
  rw [smoothingWidth, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_abs s, abs_nonneg s, bend_le (s ^ 2)]⟩

/-- The A-smoothing is the graph over the line of equal coordinates of the width and its
negative. -/
lemma mem_smoothingModelA_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ smoothingModelA ↔ |p 0 - p 1| = smoothingWidth (p 0 + p 1) ∧ p 2 = 0 := by
  refine and_congr_left' ?_
  rw [← abs_of_pos (smoothingWidth_pos (p 0 + p 1)), ← sq_eq_sq_iff_abs_eq_abs, smoothingWidth,
    Real.sq_sqrt (sq_add_bend_pos _).le]
  constructor <;> intro h <;> linarith

/-- The B-smoothing is the graph over the line of opposite coordinates of the width and its
negative. -/
lemma mem_smoothingModelB_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ smoothingModelB ↔ |p 0 + p 1| = smoothingWidth (p 0 - p 1) ∧ p 2 = 0 := by
  refine and_congr_left' ?_
  rw [← abs_of_pos (smoothingWidth_pos (p 0 - p 1)), ← sq_eq_sq_iff_abs_eq_abs, smoothingWidth,
    Real.sq_sqrt (sq_add_bend_pos _).le]
  constructor <;> intro h <;> linarith

end Canon.Skein
