/-
Simple closed curves, parametrised by the line.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parametrised simple closed curves

A closed curve of period `T` is a continuous map `γ` of the real line with `γ (t + T) = γ t`.  It is
simple if it does not meet itself before it closes up.

The curve as a set of points is `Surface.IsSimpleClosedCurve`; the tests show that the simple closed
curves of a Hausdorff space are the images of the maps of this file.

## Main definitions

* `Published2.ClosedCurve.IsSimple γ T`: the map `γ` is a simple closed curve of period `T`.
-/

namespace Published2.ClosedCurve

/-- The map `γ` from the real line to a topological space is a *simple closed curve* of period `T`,
a Jordan curve: it is continuous, `T` is positive, and `γ` passes through the same point at two
times exactly when they differ by a whole number of periods.

See more: standard textbooks
Convention: the curve is parametrised, by a periodic map of the line with its least period, often `1` or `2π`; it is an injective continuous map of a circle, which in a Hausdorff space is an embedding. -/
structure IsSimple {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (T : ℝ) : Prop where
  /-- The period is positive. -/
  period_pos : 0 < T
  /-- The curve is continuous. -/
  continuous : Continuous γ
  /-- The curve comes back to a point exactly after a whole number of periods. -/
  eq_iff (s t : ℝ) : γ s = γ t ↔ ∃ n : ℤ, s = t + n * T

end Published2.ClosedCurve
