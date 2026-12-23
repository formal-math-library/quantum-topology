/-
Angles, Gram determinant and area of a hyperbolic triangle.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hyperbolic triangles given by their sides

A triangle in hyperbolic space is determined up to isometry by the lengths `x`, `y`, `z` of its
sides.  This file gives its angles, the Gram determinant of its vertices in the hyperboloid model,
and its area as functions of these three lengths.

## Main definitions

* `Published3.HyperbolicTriangle.angle x y z`: the angle between the sides of lengths `x` and `y`.
* `Published3.HyperbolicTriangle.gramMatrix x y z`: the inner products of the vertices.
* `Published3.HyperbolicTriangle.gramDet x y z`: the negative of the determinant of this matrix.
* `Published3.HyperbolicTriangle.area x y z`: the area, which is the angle defect.
-/

noncomputable section

namespace Published3.HyperbolicTriangle

open Real

/-- The angle of a hyperbolic triangle between its sides of lengths `x` and `y`, when the third
side, the one opposite to the angle, has the length `z`. It is the number in `[0, π]` given by the
law of cosines: its cosine is `(cosh x * cosh y - cosh z) / (sinh x * sinh y)`.

See more: thurston-gt3m-notes p.31
Convention: when `x` or `y` is `0` there is no angle, and the value is `π / 2`; for numbers that are not the sides of a triangle the value is what the formula gives and has no meaning. -/
def angle (x y z : ℝ) : ℝ :=
  arccos ((cosh x * cosh y - cosh z) / (sinh x * sinh y))

/-- The Gram matrix of the vertices of a hyperbolic triangle with sides of lengths `x`, `y`, `z`:
the inner products of the three vectors of the hyperboloid model that represent the vertices, in the
order of the opposite sides. Two such vectors have as inner product the negative of the hyperbolic
cosine of the distance of the two vertices.

See more: thurston-gt3m-notes p.30 ; thurston-gt3m-notes p.28 -/
def gramMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, -cosh z, -cosh y; -cosh z, -1, -cosh x; -cosh y, -cosh x, -1]

/-- The negative of the Gram determinant of the vertices of a hyperbolic triangle with sides of
lengths `x`, `y`, `z`. In terms of the hyperbolic cosines `a`, `b`, `c` of the sides it is
`1 + 2 a b c - a² - b² - c²`. It is positive unless the three vertices lie on a line.

See more: thurston-gt3m-notes p.31 -/
def gramDet (x y z : ℝ) : ℝ :=
  -(gramMatrix x y z).det

/-- The area of a hyperbolic triangle with sides of lengths `x`, `y`, `z`: the angle defect, by
which the sum of the three angles is smaller than `π`.

See more: purcell-hyperbolic-knot-theory p.184
Convention: the positive part is taken only for the sake of three equal vertices, where the angles have no meaning and the area is `0`; for numbers that are not the sides of a triangle the value has no meaning. -/
def area (x y z : ℝ) : ℝ :=
  max 0 (π - (angle x y z + angle y z x + angle z x y))

end Published3.HyperbolicTriangle

end
