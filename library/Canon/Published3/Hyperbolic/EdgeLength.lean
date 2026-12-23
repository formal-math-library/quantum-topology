/-
The lengths of the edges of a truncated tetrahedron.
-/
import Canon.Geometry.Hyperbolic.RegularSimplex
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron

/-!
# The edge lengths of a truncated tetrahedron

Two faces of a truncated tetrahedron in hyperbolic space meet in an edge, a geodesic segment between
two of the truncation faces.

## Main definition

* `Published3.TruncatedTetrahedron.edgeLength T i j`: the length of the edge of `T` between the
  faces `i` and `j`.
-/

noncomputable section

namespace Published3

/-- The **length of the edge** of the truncated tetrahedron `T` in which its faces `i` and `j` meet.
The edge is a geodesic segment, so that its length is the greatest distance of two of its points.

See more: costantino-6j-hyperbolic-volume p.4
See more: purcell-hyperbolic-knot-theory p.289
Convention: for two faces which are tangent at infinity the edge has no point in hyperbolic space, and its length is `0`; meant for `i ≠ j`. -/
def TruncatedTetrahedron.edgeLength (T : UpperHalfSpace.TruncatedTetrahedron) (i j : Fin 4) : ℝ :=
  sSup {d | ∃ p ∈ T.edge i j, ∃ q ∈ T.edge i j, UpperHalfSpace.hyperbolicDist p q = d}

end Published3

end
