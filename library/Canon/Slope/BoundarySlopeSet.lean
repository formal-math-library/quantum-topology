/-
The set of boundary slopes of a knot in the 3-sphere.
-/
import Canon.Slope.BoundarySlope
import Canon.Algebra.Slope
import Canon.Manifold.Orientation.Sphere

/-!
# The set of boundary slopes of a knot

The boundary slopes of a knot `K` in the 3-sphere form a subset `bs_K` of `ℚ ∪ {1/0}`.  The
predicate `Knot.IsBoundarySlope` says when a ratio of two integers is a boundary slope; this file
collects the boundary slopes into one set of points of `ℚ ∪ {1/0}`, which is Mathlib's
`OnePoint ℚ`, the meridional slope `1/0` being the added point.

## Main definition

* `Knot.boundarySlopes K`: the set `bs_K` of boundary slopes of the knot `K` of the 3-sphere.
-/

open scoped Manifold

namespace Knot

/-- The set `bs_K ⊂ ℚ ∪ {1/0}` of boundary slopes of a knot `K` in the 3-sphere.  A point of
`ℚ ∪ {1/0}` belongs to it when it is `p/q` for coprime integers `p` and `q`, with `1/0` for
`q = 0`, such that `p/q` is a boundary slope of `K`: the exterior of `K` contains an essential
surface, properly embedded, whose boundary is not empty and each of whose boundary circles is
homologous in the boundary torus to `p` times the meridian plus `q` times the longitude of `K`,
or to the opposite class.

See more: futer-kalfagianni-purcell-slopes p.1
See more: garoufalidis-jones-slopes p.2
Convention: the 3-sphere has its standard orientation, which fixes the longitude and the signs of the slopes; `ℚ ∪ {1/0}` is `OnePoint ℚ`, with `1/0` the added point; the exterior, its essential surfaces and the meridian and longitude are those of `Knot.IsBoundarySlope`. -/
def boundarySlopes (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Set (OnePoint ℚ) :=
  {s | ∃ p q : ℤ, IsCoprime p q ∧ Slope.ofPair p q = s ∧
    IsBoundarySlope (Manifold.sphereOrientation 3) K p q}

end Knot
