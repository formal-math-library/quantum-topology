/-
The pairs of parameters of the double points of a closed plane curve.
-/
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Double points of a closed plane curve

A closed plane curve is given by a periodic map `γ` of the real line.  It meets itself where two
parameters that are different modulo the period have the same image.

## Main definition

* `Published2.PlaneCurve.IsDoublePair T γ a b`: the curve `γ`, closed with period `T`, has a double
  point with the parameters `a` and `b`.
-/

namespace Published2.PlaneCurve

/-- The numbers `a` and `b` are the **pair of parameters of a double point** of the curve `γ`,
closed with the period `T`: they are different modulo the period, that is, different points of the
circle `ℝ / Tℤ`, and have the same image.

See more: standard notion (H. Whitney, On regular closed curves in the plane)
Convention: the curve may run in any set `X`, not only in the plane, and the double point need be neither transverse nor free of further parameters; the periodicity of `γ` is not part of the condition. -/
def IsDoublePair {X : Type*} (T : ℝ) (γ : ℝ → X) (a b : ℝ) : Prop :=
  (a : AddCircle T) ≠ b ∧ γ a = γ b

end Published2.PlaneCurve
