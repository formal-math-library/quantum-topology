import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Polygon.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Meridians of polygonal knots

A meridian of a knot in space is a small circle around the knot.  Around an edge of a polygonal knot
it can be taken round and in the plane normal to the edge.

## Main definitions

* `Published2.PolygonMeridian.IsMeridian p i r c`: the curve `c` is a meridian circle of radius `r`
  around the middle of the edge `i` of the polygon `p`.
-/

open scoped Matrix

namespace Published2.PolygonMeridian

/-- The closed curve `c` is a **meridian circle** of radius `r` of the closed polygon `p` in space,
at the edge `i`: it runs once around the middle of the edge, on the circle of radius `r` in the
plane normal to the edge, in the positive sense for the direction of the edge.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Michel and Weber, Michel Kervaire work on knots in higher dimensions,
arXiv:1409.0704; Meier and Zupan, Bridge trisections of knotted surfaces in S^4, arXiv:1507.08370)
Convention: the curve is given by the angle and may start anywhere; by the right-hand rule the edge points along `u × v` when the circle turns from `u` to `v`; that the circle is so small that it misses the polygon is not asked. -/
def IsMeridian {n : ℕ} (p : Polygon (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (r : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin 3), Orthonormal ℝ ![u, v] ∧
    (∃ l > (0 : ℝ), p (finRotate n i) - p i = l • WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)) ∧
    ∀ t, c t = midpoint ℝ (p i) (p (finRotate n i)) + r • (Real.cos t • u + Real.sin t • v)

end Published2.PolygonMeridian
