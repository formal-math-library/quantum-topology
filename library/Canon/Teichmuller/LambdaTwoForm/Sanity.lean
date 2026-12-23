/-
Tests for the two-form of an ideal triangulation.
-/
import Canon.Teichmuller.LambdaTwoForm
import Canon.Lemmas.Teichmuller.LambdaTwoForm
import Canon.Lemmas.Teichmuller.LambdaTwoFormExamples
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.Tactic

/-!
# Tests of the exchange two-form

The form is alternating and is the sum over the faces of the cyclic wedges of their sides, each
side's logarithm with the next counterclockwise one.  It depends on the vectors through
logarithmic derivatives only.  On the once-punctured torus it takes the value `2` on the first
two coordinate vectors at `(1, 1, 1)`, it vanishes on the scaling of the horocycle, and it agrees
with the form of the flipped triangulation pulled back by the Ptolemy map.
-/

noncomputable section

open Finset

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

/-- The form is alternating. -/
theorem lambdaTwoForm_swap (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    lambdaTwoForm T y w v = -lambdaTwoForm T y v w ∧ lambdaTwoForm T y v v = 0 := by
  constructor
  · simp only [lambdaTwoForm, ← mul_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_)
    ring
  · simp [lambdaTwoForm]

/-- The form is the sum over the faces of the wedges of consecutive sides, counterclockwise. -/
theorem lambdaTwoForm_eq_sum_faces (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    lambdaTwoForm T y v w = ∑ f, ∑ k : Fin 3,
      (v (T.side f k) / y (T.side f k) * (w (T.side f (k + 1)) / y (T.side f (k + 1))) -
        w (T.side f k) / y (T.side f k) * (v (T.side f (k + 1)) / y (T.side f (k + 1)))) :=
  lambdaTwoForm_eq_sum_side_wedges T y v w

/-- The form edge by edge: each side enters with half the wedge of the side before it and itself,
minus half the wedge of the side after it and itself, so that an interior edge has two neighbours
with `+` and two with `-`. -/
theorem lambdaTwoForm_eq_sum_neighbours (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    lambdaTwoForm T y v w = 1 / 2 * ∑ f, ∑ k : Fin 3,
      ((v (T.side f (k - 1)) / y (T.side f (k - 1)) * (w (T.side f k) / y (T.side f k)) -
          w (T.side f (k - 1)) / y (T.side f (k - 1)) * (v (T.side f k) / y (T.side f k))) -
        (v (T.side f (k + 1)) / y (T.side f (k + 1)) * (w (T.side f k) / y (T.side f k)) -
          w (T.side f (k + 1)) / y (T.side f (k + 1)) * (v (T.side f k) / y (T.side f k)))) := by
  rw [lambdaTwoForm_eq_sum_faces, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three, show (0 : Fin 3) - 1 = 2 from rfl,
    show (1 : Fin 3) - 1 = 0 from rfl,
    show (2 : Fin 3) - 1 = 1 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  ring

/-- Only logarithmic derivatives enter: rescaling the coordinates and the vectors together does
not change the value. -/
theorem lambdaTwoForm_rescale (T : Surface.IdealTriangulation S F E) (y v w t : E → ℝ)
    (ht : ∀ e, t e ≠ 0) : lambdaTwoForm T (fun e => t e * y e) (fun e => t e * v e)
      (fun e => t e * w e) = lambdaTwoForm T y v w := by
  simp [lambdaTwoForm, mul_div_mul_left, ht]

namespace LambdaTwoFormExample

/-- On the once-punctured torus the value at `(1, 1, 1)` on the first two coordinate vectors is
`2`, one for each of the two triangles. -/
theorem lambdaTwoForm_torus :
    lambdaTwoForm torus ![1, 1, 1] ![1, 0, 0] ![0, 1, 0] = 2 := by
  rw [lambdaTwoForm_eq_sum_faces]
  simp [torus, Surface.IdealTriangulation.ofSide, torusSide, Fin.sum_univ_three]

/-- At another point the value is divided by the product of the two coordinates. -/
theorem lambdaTwoForm_torus_two_three :
    lambdaTwoForm torus ![2, 3, 5] ![1, 0, 0] ![0, 1, 0] = 1 / 3 := by
  rw [lambdaTwoForm_eq_sum_faces]
  simp [torus, Surface.IdealTriangulation.ofSide, torusSide, Fin.sum_univ_three]

/-- Scaling the horocycle at the puncture multiplies all three lambda lengths by one number, and
that direction is in the kernel: the form may be degenerate. -/
theorem lambdaTwoForm_torus_scaling (y w : Fin 3 → ℝ) (hy : ∀ e, y e ≠ 0) :
    lambdaTwoForm torus y y w = 0 := by
  rw [lambdaTwoForm_eq_sum_faces]
  simp [torus, Surface.IdealTriangulation.ofSide, torusSide, Fin.sum_univ_three, hy]
  ring

/-- The flip at the edge `0` preserves the form: at `(1, 1, 1)` the Ptolemy map
`y₀ ↦ (y₁² + y₂²) / y₀` sends the point to `(2, 1, 1)` and the first two coordinate vectors to
`(-2, 0, 0)` and `(2, 1, 0)`. -/
theorem lambdaTwoForm_torus_flipped :
    lambdaTwoForm flipped ![2, 1, 1] ![-2, 0, 0] ![2, 1, 0] =
      lambdaTwoForm torus ![1, 1, 1] ![1, 0, 0] ![0, 1, 0] := by
  rw [lambdaTwoForm_torus, lambdaTwoForm_eq_sum_faces]
  simp [flipped, Surface.IdealTriangulation.ofSide, flippedSide, torusSide, Surface.flipSide,
    Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

end LambdaTwoFormExample

end Teichmuller

end
