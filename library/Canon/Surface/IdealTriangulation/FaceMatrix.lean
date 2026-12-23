/-
The face matrix of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.Data.Matrix.Basic

/-!
# The face matrix of a triangulation

Each triangle of a triangulation of an oriented surface has a matrix, with rows and columns
indexed by all the edges of the triangulation: it records which of the three sides of the
triangle follows which when one goes around the triangle counterclockwise, and it is zero when
two sides of the triangle are glued to each other.  The face matrix of the triangulation is the
sum of the matrices of its triangles.  In the quantum Teichmüller theory of a triangulated
surface it gives the commutation exponents of the generators attached to the edges.

## Main definitions

* `Surface.IdealTriangulation.faceMatrixAt`: the matrix of one face.
* `Surface.IdealTriangulation.faceMatrix`: the face matrix of an ideal triangulation.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]

/-- The matrix `Q_τ` of the face `f` of an ideal triangulation, with rows and columns indexed
by the edges of the triangulation.  If two sides of the face lie on the same edge, the face is
self-folded and the matrix is zero.  Otherwise the three sides are three different edges, and
the matrix is the signed count of corners `Surface.skewAdjacency` of this one triangle: the
entry is `1` at a pair of edges of which the second follows the first counterclockwise around
the face, `-1` at such a pair in the other order, and `0` elsewhere. -/
def faceMatrixAt (T : IdealTriangulation S F E) (f : F) : Matrix E E ℤ :=
  if Function.Injective (T.side f) then Surface.skewAdjacency fun _ : Unit => T.side f else 0

/-- The *face matrix* `Q_Δ` of an ideal triangulation `T`, also called its signed adjacency
matrix: the sum over the faces of `T` of the matrices `Q_τ` of the faces,
`Surface.IdealTriangulation.faceMatrixAt`.  Its rows and columns are indexed by the edges of
`T`.  A face whose three sides `a`, `b`, `c`, in counterclockwise order, are different edges
contributes `1` to the entries at `(a, b)`, `(b, c)`, `(c, a)` and `-1` to the entries at
`(b, a)`, `(c, b)`, `(a, c)`; a self-folded face contributes nothing.  The matrix is
antisymmetric.

See more: le-quantum-teichmuller-trace-map p.8
See more: le-quantum-teichmuller-trace-map p.9; le-quantum-teichmuller-trace-map p.9
Convention: the sides `0, 1, 2` of a face are listed counterclockwise, as in `Surface.IdealTriangulation`; rows and columns run over all edges, boundary edges included. -/
def faceMatrix (T : IdealTriangulation S F E) : Matrix E E ℤ :=
  ∑ f, T.faceMatrixAt f

end Surface.IdealTriangulation
