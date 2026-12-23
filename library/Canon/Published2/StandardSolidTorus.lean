/-
The standard solid torus in Euclidean 3-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The standard solid torus in `ℝ³`

The standardly embedded solid torus in `ℝ³` is the tube of constant thickness around a round circle
in the horizontal plane.  Its boundary, for a tube thinner than the circle is wide, is the standard
torus, on which the torus knots lie.

## Main definitions

* `Published2.StandardSolidTorus.solidTorus R r`: the closed tube of radius `r` around the circle
  of radius `R`.
-/

namespace Published2.StandardSolidTorus

/-- The **standard solid torus** in `ℝ³` of radii `R` and `r`, for `0 < r < R`: the points at
distance at most `r` from the circle of radius `R` around the origin in the horizontal plane.

See more: morton-samuelson-homflypt-skein-algebra p.17
See more: cdm-vassiliev-book p.18
Convention: the circle lies in the plane `x₂ = 0` with its centre at the origin; the boundary torus belongs to the solid torus; the definition makes sense for all real `R` and `r`, and is a solid torus for `0 < r < R`. -/
def solidTorus (R r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.cthickening r {x | ‖x‖ = R ∧ x 2 = 0}

end Published2.StandardSolidTorus
