/-
The axis of a hyperbolic matrix in the upper half-plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# The axis of a hyperbolic matrix

A hyperbolic matrix with the rows `(a, b)` and `(c, d)` acts on the upper half-plane as an isometry
with two fixed points on the boundary, the roots of `c x² + (d - a) x - b`.  The geodesic that joins
them is the axis of the isometry.

## Main definitions

* `Published2.HyperbolicAxis.axis g`: the axis of `g`.
* `Published2.HyperbolicAxis.greaterFixedPoint g`: the greater of the two real fixed points of `g`.
-/

open UpperHalfPlane Matrix

namespace Published2.HyperbolicAxis

/-- The *axis* of a hyperbolic matrix `g` with the rows `(a, b)` and `(c, d)`: the geodesic of the
upper half-plane that joins the two fixed points of `g` on the boundary.  Its equation is
`c |z|² + (d - a) Re z - b = 0`, that of a half-circle with the centre on the real line, or, for
`c = 0`, of a vertical line.

See more: standard textbooks
Convention: the axis is a set of points, without a direction; for an elliptic or parabolic matrix, which has no axis, the set is empty, and for a scalar matrix it is the whole upper half-plane. -/
def axis (g : GL (Fin 2) ℝ) : Set ℍ :=
  {z | g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1 = 0}

/-- The *greater fixed point* of a hyperbolic matrix `g` with the rows `(a, b)` and `(c, d)`, where
`c ≠ 0`: the greater of the two real numbers that `g` fixes as a Möbius transformation, which are
the end points of its axis.

See more: standard textbooks
Convention: the formula is for `c ≠ 0`, which holds for every hyperbolic matrix with determinant one and integral entries; for `c = 0`, where the point at infinity is fixed, the value is `0`. -/
noncomputable def greaterFixedPoint (g : GL (Fin 2) ℝ) : ℝ :=
  (g 0 0 - g 1 1) / (2 * g 1 0) + √g.val.discr / (2 * |g 1 0|)

end Published2.HyperbolicAxis
