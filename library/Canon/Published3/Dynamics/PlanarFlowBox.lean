/-
The flow box of a flow of the plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Flow

/-!
# The flow box of a planar flow

Near a point `p` at which its velocity is not zero a flow of the plane is straightened by the
coordinates that a transversal segment gives: the segment through `p` perpendicular to the velocity
is moved along by the flow.

## Main definitions

* `Published3.planarFlowBox φ p`: these coordinates, a map from pairs `(t, s)` to the plane.
-/

namespace Published3

/-- The **flow box** at the point `p` of a flow `φ` of the plane: the map that takes `(t, s)` to the
point where the flow is at the time `t` if it starts at the point `p + s i v` of the line through
`p` perpendicular to the velocity `v` of the flow at `p`.  For the flow of a vector field `V` the
velocity is `V p`; where this is not zero the flow box is a chart near `(0, 0)`, in which the flow
is the translation of `t`.

See more: Sastry, Differential equations, Lecture 24: Rectification, §1.1, Theorem 1.1.3 and its proof ;
standard
Convention: the transversal is `s ↦ p + s i v`, with the speed of `v` and pointing to its left; if the flow is not differentiable in time at `p`, then `v = 0`. -/
noncomputable def planarFlowBox (φ : Flow ℝ ℂ) (p : ℂ) (q : ℝ × ℝ) : ℂ :=
  φ q.1 (p + q.2 * (Complex.I * deriv (fun t => φ t p) 0))

end Published3
