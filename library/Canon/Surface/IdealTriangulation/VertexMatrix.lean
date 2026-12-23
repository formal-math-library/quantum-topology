/-
The vertex matrix of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.ClockwiseSign
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The vertex matrix of a triangulation

A triangulation of a marked surface whose marked points lie on the boundary has, next to its
face matrix, a second integer matrix with rows and columns indexed by the edges: the vertex
matrix.  A point in the interior of an edge cuts the edge into two half-edges, one at each of
its ends, and the half-edges at a marked point are ordered clockwise around it.  The entry of the
vertex matrix at two edges adds up the local clockwise signs of their half-edges at all the
marked points.  It gives the commutation exponents of the edges in the skein algebra of the
marked surface, and Muller calls it the orientation matrix of the triangulation.

## Main definitions

* `Surface.IdealTriangulation.vertexMatrix`: the vertex matrix of an ideal triangulation.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The *vertex matrix* `P(Δ)` of an ideal triangulation `T` all of whose vertices lie on the
boundary of the surface, with rows and columns indexed by the edges of `T`.  Every edge has two
half-edges, one at each of its two ends, and each half-edge is incident to one vertex.  The
entry at the edges `a`, `b` is the sum of the local clockwise signs `P_p(a', b')` over the
vertices `p`, the half-edges `a'` of `a` and the half-edges `b'` of `b`.  So it is the number of
pairs of a half-edge of `a` and a half-edge of `b` at a common vertex such that the half-edge of
`a` is clockwise to the half-edge of `b` at this vertex, minus the number of such pairs in which
the half-edge of `a` is counterclockwise to the half-edge of `b`.  The triangulation has finitely
many faces, hence finitely many vertices and half-edges, and the sums are finite.

See more: le-quantum-teichmuller-trace-map p.9
See more: le-quantum-teichmuller-trace-map p.10; le-quantum-teichmuller-trace-map p.9 ; le-quantum-teichmuller-trace-map p.10
Convention: a vertex in the interior of the surface, which the source excludes, contributes zero; the half-edges of one edge, which the source does not compare, are compared as any others, and the diagonal is zero; the sides `0, 1, 2` of a face are listed counterclockwise, as in `Surface.IdealTriangulation`. -/
noncomputable def vertexMatrix [Fintype F] (T : IdealTriangulation S F E) : Matrix E E ℤ :=
  Matrix.of fun a b => ∑ᶠ (p : T.Vertex) (a' : T.HalfEdge) (b' : T.HalfEdge)
    (_ : a'.edge = a) (_ : b'.edge = b), T.clockwiseSign p a' b'

end Surface.IdealTriangulation
