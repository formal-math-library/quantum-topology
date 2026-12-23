/-
The signed adjacency matrix of one triangle of a triangulation.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The matrix of a triangle

The exchange matrix of a triangulated surface, its signed adjacency matrix, is a sum of matrices of
its triangles. The matrix of a triangle records which of its three sides follows which, and it is
zero when two sides of the triangle are glued to each other. The triangles are given by a labelling
`side : F → Fin 3 → E` of their sides by edges, which is `T.side` for an ideal triangulation `T`.

## Main definitions

* `Published2.SideLabelling.triangleMatrix side f`: the matrix of the triangle `f`.
-/

namespace Published2

namespace SideLabelling

variable {F E : Type*} [DecidableEq E]

/-- The *matrix* `Q_f` of the triangle `f`, with rows and columns indexed by all the edges, for a
labelling `side : F → Fin 3 → E` of the sides of triangles by edges. If two sides of `f` lie on the
same edge, the triangle is self-folded and the matrix is zero. Otherwise its three sides are three
different edges `a, b, c` in counterclockwise order, and `Q_f` is antisymmetric with the entry `1`
at `(a, b)`, `(b, c)` and `(c, a)`, and `0` at all pairs that contain another edge.

The sum of these matrices over all triangles is the face matrix of the triangulation, the negative
of the signed adjacency matrix of Fomin, Shapiro and Thurston when no triangle is self-folded.

See more: le-quantum-teichmuller-trace-map p.9
Convention: the sides `0, 1, 2` of a triangle are listed counterclockwise, as in `Surface.IdealTriangulation`, and the entry at two sides is `1` when the second follows the first counterclockwise. -/
def triangleMatrix (side : F → Fin 3 → E) (f : F) : Matrix E E ℤ :=
  if Function.Injective (side f) then Surface.skewAdjacency fun _ : Unit => side f else 0

end SideLabelling

end Published2
