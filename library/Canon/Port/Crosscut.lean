/-
Crosscuts of the closed unit disc, as parametrised arcs.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Crosscuts of the closed unit disc

A crosscut is an arc in the closed unit disc of `ℂ` that meets the unit circle exactly in its two
end points.

## Main definitions

* `Port.IsDiscCrosscut`: a path is a crosscut of the closed unit disc.
-/

noncomputable section

open Set Metric

namespace Port

/-- A path `γ` is a crosscut of the closed unit disc of the complex plane when it is continuous
and injective on the parameters from `0` to `1` inclusive, its two end values `γ 0` and `γ 1` lie
on the unit circle, and its values at the parameters strictly between lie in the open disc.

See more: standard textbooks
Convention: a path is given as a function on all real numbers, and only its values at parameters from `0` to `1` inclusive matter. -/
structure IsDiscCrosscut (γ : ℝ → ℂ) : Prop where
  /-- The path is continuous, up to and including its two ends. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- The path does not pass twice through a point; in particular its ends differ. -/
  injOn : InjOn γ (Icc 0 1)
  /-- The first end lies on the unit circle. -/
  left_mem_sphere : γ 0 ∈ sphere (0 : ℂ) 1
  /-- The second end lies on the unit circle. -/
  right_mem_sphere : γ 1 ∈ sphere (0 : ℂ) 1
  /-- The points between the ends lie in the open disc. -/
  mapsTo_ball : MapsTo γ (Ioo 0 1) (ball (0 : ℂ) 1)

end Port
