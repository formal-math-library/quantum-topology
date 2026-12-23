/-
The skew-adjacency matrix and the signed adjacency matrix of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The skew-adjacency matrix of a triangulation

The skew-adjacency matrix of an ideal triangulation measures when two ends of edges are
immediately clockwise of each other at a common vertex.  This happens exactly at the corners of
the faces: the sides `0, 1, 2` of each face being read counterclockwise, at the corner between
the sides `k` and `k + 1` of a face the end of the side `k + 1` is the next one clockwise after
the end of the side `k`.  The matrix counts these corners with signs.  Restricted to the columns
of the edges that are not on the boundary, it is Muller's exchange matrix of a triangulated
marked surface.

A surface with punctures can have self-folded triangles: two sides of the triangle are glued to
each other along an edge that runs from a puncture to the base point of a loop, the third side.
The corners of such a triangle cancel in the count.  The signed adjacency matrix of Fomin,
Shapiro and Thurston, which is defined for punctured surfaces, is another matrix: it has the
opposite sign, and in it the folded edge counts as the loop around it.

## Main definitions

* `Surface.IdealTriangulation.skewAdjacency`: the skew-adjacency matrix of an ideal
  triangulation, with rows and columns indexed by the edges.
* `Surface.skewAdjacency side`: the signed count of corners beneath it, for any labelling
  `side : F → Fin 3 → E` of the sides of finitely many triangles.
* `Surface.enclosingEdges side i`: the loop around `i` when `i` is folded and `i` itself
  otherwise, as a finite set.
* `Surface.IdealTriangulation.signedAdjacency`: the signed adjacency matrix of Fomin, Shapiro and
  Thurston, indexed by the arcs.
-/

namespace Surface

variable {F E : Type*} [Fintype F] [DecidableEq E]

/-- The signed count of corners of a labelling `side : F → Fin 3 → E` of the sides of finitely
many triangles, each read counterclockwise: the entry at the edges `i`, `j` is the number of
corners `(f, k)` at which `i` is the side `k` and `j` the side `k + 1`, minus the number of
corners at which `j` is the side `k` and `i` the side `k + 1`.

At such a corner the two sides share the vertex `k + 1` of the triangle, and there the end of the
side `k + 1` is immediately clockwise of the end of the side `k`.  For the labelling of an ideal
triangulation this is its skew-adjacency matrix, `Surface.IdealTriangulation.skewAdjacency`. -/
def skewAdjacency (side : F → Fin 3 → E) : Matrix E E ℤ :=
  Matrix.of fun i j => ∑ f, ∑ k : Fin 3,
    ((if side f k = i ∧ side f (k + 1) = j then 1 else 0) -
      (if side f k = j ∧ side f (k + 1) = i then 1 else 0))

/-- The *skew-adjacency matrix* `Q^Δ` of an ideal triangulation `T`, with rows and columns
indexed by the edges of `T`, the boundary edges included.  The entry at the edges `i`, `j` is
the sum, over the pairs of an end of `i` and an end of `j`, of `1` when the end of `j` comes
immediately clockwise of the end of `i` at a common vertex, of `-1` when the end of `i` comes
immediately clockwise of the end of `j`, of the sum of the two when both hold, and of `0`
otherwise.  The end of the side `k + 1` of a face is immediately clockwise of the end of the
side `k` at the corner between them, and an end and the next end clockwise of it bound exactly
one corner.  So the entry is the signed count of corners `Surface.skewAdjacency` of the labelling
of the sides of the faces of `T`.  The matrix is skew-symmetric and its entries lie between `-2`
and `2`.

Clockwise is meant for the orientation of the surface for which the sides `0, 1, 2` of every face
are counterclockwise.  For a triangulation of an oriented marked surface
(`Skein.MullerSkein.IsTriangulation`) this is the given one, and the entry is the sum of the source
over the ends of the arcs at the marked points
(`RefinedNotions.skewAdjacency_eq_sum_isImmediatelyClockwise`).  So the matrix depends on the oriented
surface and the arcs alone (`RefinedNotions.skewAdjacency_eq_of_isTriangulation`), and for the opposite
orientation it changes its sign (`RefinedNotions.skewAdjacency_eq_neg_of_isTriangulation_neg`).

The count is taken literally for every triangulation.  On Muller's marked surfaces all the marked
points lie on the boundary and no triangle is self-folded; with punctures, the row of an edge
folded inside a loop is zero.  This is then not the matrix of Fomin, Shapiro and Thurston, for
which see `Surface.IdealTriangulation.signedAdjacency`.

Convention: the sides of a face are listed counterclockwise, so at a corner the side `k + 1` is immediately clockwise of the side `k`; vertices in the interior, which Muller excludes, are allowed, with the same count of ends.

See more: muller-skein-cluster-marked-surfaces p.23; muller-skein-cluster-marked-surfaces p.23 -/
def IdealTriangulation.skewAdjacency {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) : Matrix E E ℤ :=
  Surface.skewAdjacency T.side

/-- The corners at which the edge `i` is folded in a labelling `side : F → Fin 3 → E` of the
sides of finitely many triangles: the pairs `(f, k)` such that the sides `k` and `k + 1` of the
face `f` both lie on `i`.  These two sides are then glued to each other, the face `f` is a
self-folded triangle, and its third side `k + 2` is a loop around `i`. -/
def foldedCorners (side : F → Fin 3 → E) (i : E) : Finset (F × Fin 3) :=
  Finset.univ.filter fun p => side p.1 p.2 = i ∧ side p.1 (p.2 + 1) = i

/-- The edges that stand for the edge `i` in the signed adjacency matrix of a labelling
`side : F → Fin 3 → E` of the sides of finitely many triangles.  If `i` is folded in a face, that
is if it is two consecutive sides `k`, `k + 1` of a face, the set holds the third side `k + 2`
of that face, the loop that encloses `i`; otherwise it is `{i}`.  For the labelling of an ideal
triangulation the set has exactly one element, the edge written `π_T(i)` by Fomin, Shapiro and
Thurston. -/
def enclosingEdges (side : F → Fin 3 → E) (i : E) : Finset E :=
  if (foldedCorners side i).Nonempty then
    (foldedCorners side i).image fun p => side p.1 (p.2 + 2)
  else {i}

/-- The *signed adjacency matrix* `B(T)` of an ideal triangulation `T`, the matrix of Fomin,
Shapiro and Thurston.  Its rows and columns are indexed by the arcs of `T`, that is by the edges
that are not boundary edges.  For an arc `i` let `π(i)` be the loop around `i` if a self-folded
face of `T` is folded along `i`, and `i` itself if not; this is the edge that stands for `i` in
`Surface.enclosingEdges`.  A face of `T` that is not self-folded adds `1` to the entry at the
arcs `i`, `j` if `π(i)` and `π(j)` are two of its sides and, going around the face clockwise,
`π(j)` comes right after `π(i)`; it adds `-1` if `π(j)` comes right after `π(i)` going
counterclockwise; the self-folded faces add nothing.  The matrix is skew-symmetric and its
entries lie between `-2` and `2`.

As the corners of a self-folded face cancel in the skew-adjacency matrix, the entry at `i`, `j`
is the negative of the entry of that matrix at `π(i)`, `π(j)`.  The two matrices are negatives
of each other at the arcs when no face is self-folded.

Convention: the sides `0, 1, 2` of a face are listed counterclockwise, as in `Surface.IdealTriangulation`, so going clockwise around a face the side `k` comes right after the side `k + 1`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14 -/
def IdealTriangulation.signedAdjacency {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) :
    Matrix {e : E // ¬ T.IsBoundaryEdge e} {e : E // ¬ T.IsBoundaryEdge e} ℤ :=
  Matrix.of fun i j =>
    -∑ e ∈ enclosingEdges T.side i, ∑ e' ∈ enclosingEdges T.side j, T.skewAdjacency e e'

end Surface
