/-
The ribbons of the picture of the S-move as continuous legs of the two balls.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Picture
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Turned

/-!
# The legs of the picture

In the picture `hopfFigure` the leg of a coupon in a ball goes on, read in the slab of that ball,
as the track over its hole and then, by the same formula of the shell, as the ribbon in the column
of the arc.  So each ribbon is the image of one curve in one of the two slabs.

## Main definitions

* `BordismPresentation.ModularFunctor.legPath`, `colegPath`: the curves in the slabs.
* `BordismPresentation.ModularFunctor.hopfLeg`, `hopfColeg`: their images in the sphere.
-/

open scoped Manifold ContDiff
open Set RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The place of the hole `k` on the face of the slab. -/
def holePlace (k : ℕ) : ℝ :=
  (wordPlacement 3).pos k + 1 / 2

/-- The leg of the coupon of the first ball to the hole `k`, continued over the face as the
vertical line over the hole. -/
def legPath (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, holePlace k +
    (1 - smoothStep (1 / 3) (2 / 3) (24 * t - 14)) * (1 / 4 - holePlace k / 2), t)

/-- The leg of the coupon of the second ball from the hole `k`, continued below the face as the
vertical line under the hole. -/
def colegPath (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, holePlace k + smoothStep (1 / 3) (2 / 3) (3 * t) * (1 / 4 - holePlace k / 2), t)

/-- The ribbon from the coupon of the first ball through the hole `k` in the sphere. -/
def hopfLeg (k : ℕ) (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  hopfChart holeMotion (legPath k t)

/-- The ribbon through the hole `k` to the coupon of the second ball in the sphere. -/
def hopfColeg (k : ℕ) (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  hopfCochart turnedMotion (colegPath k t)

theorem contDiff_legPath (k : ℕ) : ContDiff ℝ ∞ (legPath k) := by
  unfold legPath
  exact contDiff_const.prodMk ((contDiff_const.add ((contDiff_const.sub
    ((contDiff_smoothStep _ _).comp (by fun_prop))).mul contDiff_const)).prodMk contDiff_id)

theorem contDiff_colegPath (k : ℕ) : ContDiff ℝ ∞ (colegPath k) := by
  unfold colegPath
  exact contDiff_const.prodMk ((contDiff_const.add
    (((contDiff_smoothStep _ _).comp (by fun_prop)).mul contDiff_const)).prodMk contDiff_id)

/-- From the face of the drawing on, the leg is over its hole. -/
theorem legPath_of_ge (k : ℕ) {t : ℝ} (ht : 11 / 18 ≤ t) :
    legPath k t = (1 / 2, holePlace k, t) := by
  rw [legPath, smoothStep_of_ge (by norm_num) (by linarith), sub_self, zero_mul, add_zero]

/-- Up to the face of the drawing the leg is under its hole. -/
theorem colegPath_of_le (k : ℕ) {t : ℝ} (ht : t ≤ 1 / 9) :
    colegPath k t = (1 / 2, holePlace k, t) := by
  rw [colegPath, smoothStep_of_le (by norm_num) (by linarith), zero_mul, add_zero]

end BordismPresentation.ModularFunctor

end
