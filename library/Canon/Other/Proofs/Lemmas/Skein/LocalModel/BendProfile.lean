import Canon.Other.Proofs.Skein.ModelBox
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The profile of a smoothed crossing

In the coordinates along the diagonals of a crossing of two lines the two arcs of a smoothing are
the graphs of `± smoothingWidth`, a positive smooth function that is the absolute value away from
the bend of the models.
-/

noncomputable section

open scoped ContDiff

namespace Canon.Skein

lemma sq_add_bend_pos (w : ℝ) : 0 < w ^ 2 + 4 * bend (w ^ 2) := by
  rcases lt_or_ge (w ^ 2) (1 / 4) with h | h
  · nlinarith [bend_pos h, sq_nonneg w]
  · rw [bend_eq_zero h]; linarith

/-- The difference of the coordinates on the two arcs of a smoothing, as a function of their sum:
up to sign, the distance of an arc from the axis that separates it from the other. -/
def smoothingWidth (w : ℝ) : ℝ := √(w ^ 2 + 4 * bend (w ^ 2))

lemma smoothingWidth_pos (w : ℝ) : 0 < smoothingWidth w := Real.sqrt_pos.2 (sq_add_bend_pos w)

lemma sq_smoothingWidth (w : ℝ) : smoothingWidth w ^ 2 = w ^ 2 + 4 * bend (w ^ 2) :=
  Real.sq_sqrt (sq_add_bend_pos w).le

lemma smoothingWidth_eq_abs {w : ℝ} (h : bend (w ^ 2) = 0) : smoothingWidth w = |w| := by
  rw [smoothingWidth, h, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

lemma smoothingWidth_of_half_le_abs {w : ℝ} (h : 1 / 2 ≤ |w|) : smoothingWidth w = |w| :=
  smoothingWidth_eq_abs (bend_eq_zero (by nlinarith [sq_abs w]))

lemma contDiff_smoothingWidth : ContDiff ℝ ∞ smoothingWidth :=
  ((contDiff_id.pow 2).add (contDiff_const.mul (contDiff_bend.comp (contDiff_id.pow 2)))).sqrt
    fun w => (sq_add_bend_pos w).ne'

end Canon.Skein

end
