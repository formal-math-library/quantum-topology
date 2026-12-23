import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The regular polygons of the plane

The regular `n`-gon of the plane `ℂ` with its vertices at the `n`-th roots of unity, as a closed
region, with its vertices and its edges numbered in the positive sense from the vertex `1`.

## Main definitions

* `Skein.regularPolygonVertex n k`: the vertex `exp (2 π i k / n)`.
* `Skein.regularPolygon n`: the polygon, the convex hull of its vertices.
* `Skein.regularPolygonEdge n k`: the edge from the vertex of number `k` to the next one, as a map
  of the interval `[0, 1]`.
-/

namespace Skein

/-- The vertex of number `k` of the regular `n`-gon of the plane: the point `exp (2 π i k / n)` of
the unit circle. The vertices of numbers `k` and `k + n` are the same point. -/
noncomputable def regularPolygonVertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- The regular `n`-gon of the plane, as a closed region: the convex hull of its `n` vertices,
the points `exp (2 π i k / n)` of the unit circle. -/
def regularPolygon (n : ℕ) : Set ℂ :=
  convexHull ℝ (Set.range fun k : Fin n => regularPolygonVertex n k)

/-- The edge of number `k` of the regular `n`-gon, run from the vertex of number `k` to the
vertex of number `k + 1` at constant speed by the parameter in `[0, 1]`. -/
noncomputable def regularPolygonEdge (n k : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℂ :=
  AffineMap.lineMap (regularPolygonVertex n k) (regularPolygonVertex n (k + 1)) (t : ℝ)

end Skein
