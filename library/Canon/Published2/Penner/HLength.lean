/-
The h-length of a corner of a decorated ideal triangle.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# h-lengths

An ideal triangle with a horocycle at each ideal vertex is given by three vectors of the plane, as in
`Published2.Penner.horocycle`.  The two sides at a vertex cut a segment out of its horocycle, and the
length of this segment is the h-length of the corner.  It is a quotient of determinants, which makes
sense over every field; over the complex numbers it is the complex length of a side of the triangle that
a decorated ideal tetrahedron cuts out of a horosphere.

## Main definitions

* `Published2.Penner.hLength u v w`: the h-length of the corner at `u` of the triangle `u v w`.
-/

namespace Published2.Penner

open Matrix

/-- The *h-length* of the corner at the vertex `u` of the ideal triangle `u v w` with a horocycle at each
vertex, given by three vectors of the plane: the signed length of the piece of the horocycle at `u`
between the sides `u v` and `u w`.  It is the lambda length of the opposite side, divided by the lambda
lengths of the two sides at `u`, each lambda length being a determinant.

See more: penner-cell-decomposition-compactification p.8 ; gtz-complex-volume-sl p.33
Convention: over any field, and with a sign, `v / det (u, v) - w / det (u, w)` being `hLength u v w` times `u`; for real vectors with lambda lengths `exp (δ / 2)` the absolute value is the hyperbolic length itself, not its half; if two of the three vertices agree, so that there is no triangle, the value is `0`. -/
def hLength {K : Type*} [Field K] (u v w : Fin 2 → K) : K :=
  det (of ![v, w]) / (det (of ![u, v]) * det (of ![u, w]))

end Published2.Penner
