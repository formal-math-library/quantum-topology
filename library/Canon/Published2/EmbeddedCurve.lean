/-
Smooth curves embedded in a real normed space: near a point, and as a system of closed curves and
lines.
-/
import Canon.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Embedded smooth curves

A one-dimensional submanifold without boundary of a vector space is given either as a set or by
parametrisations of its components, which are closed curves and lines.

## Main definitions

* `Published2.EmbeddedCurve.IsCurveAt S p`: the set `S` is an embedded smooth curve near its
  point `p`.
* `Published2.EmbeddedCurve.IsCurveSystem T c`: the curves `c i` of periods `T i` parametrise a
  properly embedded one-dimensional submanifold.
-/

open scoped ContDiff Topology

namespace Published2.EmbeddedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subset `S` of the finite-dimensional real normed space `E` is an **embedded smooth curve
near the point** `p`: the point lies on `S`, and the part of `S` in some neighbourhood of `p` is a
smooth one-dimensional submanifold of `E`.  In the plane this says that near `p` the set `S` is the
zero set of a smooth real function whose differential at `p` is not zero.

See more: standard textbooks -/
def IsCurveAt (S : Set E) (p : E) : Prop :=
  p ∈ S ∧ ∃ U ∈ 𝓝 p, HigherBord.IsSubmanifold 1 (S ∩ U)

/-- The curves `c i : ℝ → E` are a **system of curves** in the real normed space `E`, the
parametrised form of a properly embedded one-dimensional submanifold without boundary.  They are
smooth with nowhere vanishing velocity, and `c i` has the period `T i`: it is a closed curve, a map
of the circle `ℝ / T i ℤ`, if `T i` is not zero, and a line, a map of `ℝ` itself, if `T i` is zero.
Together these maps embed the disjoint union of all the circles and lines in `E` as a closed subset.
So no curve has a double point, no two have a common point, and a compact subset of `E` meets only
finitely many of them, each in a compact set of parameters.

See more: standard textbooks
Convention: the period of a line is zero; the components are numbered by any type, the empty system being allowed. -/
structure IsCurveSystem {ι : Type*} (T : ι → ℝ) (c : ι → ℝ → E) : Prop where
  /-- The curves are smooth. -/
  contDiff (i : ι) : ContDiff ℝ ∞ (c i)
  /-- Their velocities do not vanish. -/
  deriv_ne_zero (i : ι) (t : ℝ) : deriv (c i) t ≠ 0
  /-- They have the given periods. -/
  periodic (i : ι) : Function.Periodic (c i) (T i)
  /-- The disjoint union of circles and lines is embedded as a closed subset. -/
  isClosedEmbedding : Topology.IsClosedEmbedding
    fun x : Σ i, AddCircle (T i) => (periodic x.1).lift x.2

end Published2.EmbeddedCurve
