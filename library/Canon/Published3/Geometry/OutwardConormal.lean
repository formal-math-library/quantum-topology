/-
The outward unit conormal along the boundary of an oriented surface in three-space.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The outward conormal of a surface with boundary

Along the boundary of an oriented surface of `ℝ³` there is one unit vector that is tangent to the
surface, orthogonal to the boundary and points out of the surface, the outward conormal.

## Main definitions

* `Published3.outwardConormal γ N`: the outward unit conormal along the boundary curve `γ` of a
  surface with unit normal field `N`.
-/

open scoped Matrix

noncomputable section

namespace Published3

/-- The **outward unit conormal** along the boundary curve `γ` of an oriented surface in `ℝ³`, at
the parameter `t`: the normalised cross product `(γ' × N) / ‖γ' × N‖` of the velocity of the curve
and the normal `N` of the surface, `N t` being the normal at the point `γ t`.  The curve runs in the
direction of the boundary orientation, so that the outward conormal, the velocity and the normal
form a positively oriented basis of `ℝ³`.

See more: standard textbooks
Convention: the boundary is directed by the rule "outward vector first", so that the surface lies on its left, seen from the side to which `N` points; the value is `0` where the velocity and `N` are linearly dependent, which does not happen on a regular curve with normal vectors `N` of a surface containing it. -/
def outwardConormal (γ N : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((deriv γ t).ofLp ⨯₃ (N t).ofLp)
  ‖w‖⁻¹ • w

end Published3
