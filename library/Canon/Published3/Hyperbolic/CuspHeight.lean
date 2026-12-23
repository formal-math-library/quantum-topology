/-
The height of a point of hyperbolic 3-space at a cusp.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# The height at a cusp

## Main definition

* `Published3.cuspHeight g p`: the height of the point `p` seen from the cusp `g ∞`.
-/

noncomputable section

open Hyperbolic

open scoped MatrixGroups

namespace Published3

/-- The **height of a point at a cusp**: a cusp is given by an element `g` of `SL(2, ℂ)`, its frame,
that carries the point `∞` to it. The height of `p` is the coordinate `t` of the point `(z, t)` of
the upper half-space to which the inverse of `g` carries `p`. The points of a given height are a
horosphere at the cusp.

See more: standard textbooks
Convention: another frame of the same cusp multiplies the height by a positive constant. -/
def cuspHeight (g : SL(2, ℂ)) (p : UpperHalfSpace) : ℝ :=
  (g⁻¹ • p).t

end Published3

end
