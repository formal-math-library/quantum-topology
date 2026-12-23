/-
The figure-eight curve.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The figure-eight curve

A closed plane curve in the shape of the digit eight, with a single double point.

## Main definitions

* `Published3.figureEightCurve`: the figure-eight curve `t ↦ (sin t, sin 2t)`.
-/

namespace Published3

/-- The **figure-eight curve** `t ↦ (sin t, sin 2t)`, the Lissajous curve of two oscillations in
phase whose frequencies are as `1` to `2`.  It is the lemniscate of Gerono stretched to the height
`1`.

See more: standard textbooks -/
noncomputable def figureEightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t, Real.sin (2 * t)]

end Published3
