/-
The inner part of the face matrix of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.FaceMatrix
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# The inner part of the face matrix

The face matrix of a triangulation has one row and one column for every edge.  The edges that
lie in the boundary of the surface play no role in the Chekhov–Fock algebra of the
triangulation, whose generators are attached to the inner edges only: their commutation
exponents are the entries of the face matrix at two inner edges.  These entries form a square
matrix of their own.

## Main definitions

* `Surface.IdealTriangulation.innerFaceMatrix`: the face matrix of an ideal triangulation
  restricted to the rows and the columns of its inner edges.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]

/-- The matrix `Q̊` of an ideal triangulation `T`: the face matrix `Q` of `T`
(`Surface.IdealTriangulation.faceMatrix`) restricted to the rows and the columns of the inner
edges of `T`, the edges that are not boundary edges
(`Surface.IdealTriangulation.IsInteriorEdge`).  Its rows and its columns are indexed by the
inner edges, and its entry at two inner edges `a`, `b` is the entry `Q(a, b)` of the face
matrix.

See more: le-quantum-teichmuller-trace-map p.10
See more: le-quantum-teichmuller-trace-map p.17; le-quantum-teichmuller-trace-map p.10 ; le-quantum-teichmuller-trace-map p.17
Convention: the triangulation is a `Surface.IdealTriangulation`, marked points in the interior of the surface allowed, with the sides `0, 1, 2` of a face listed counterclockwise; the set of the inner edges is the type of the edges that are not boundary edges. -/
def innerFaceMatrix (T : IdealTriangulation S F E) :
    Matrix {e : E // T.IsInteriorEdge e} {e : E // T.IsInteriorEdge e} ℤ :=
  T.faceMatrix.submatrix Subtype.val Subtype.val

end Surface.IdealTriangulation
