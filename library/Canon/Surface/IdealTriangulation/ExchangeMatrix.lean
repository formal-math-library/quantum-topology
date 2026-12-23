/-
The exchange matrix and the orientation matrix of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Logic.Relation

/-!
# The exchange matrix and the orientation matrix of an ideal triangulation

The cluster algebra of a triangulated surface has one seed for each triangulation.  Its cluster
variables are the edges of the triangulation; the boundary edges are frozen and the other edges
are exchangeable.  The exchange matrix of the seed is formed by the columns of the skew-adjacency
matrix of the triangulation at the exchangeable edges.  In the quantum cluster algebra of a
surface whose marked points lie on the boundary, the quasi-commutation of the edges is governed by
the orientation matrix, which compares the positions of all the ends of two edges at their common
vertices.

## Main definitions

* `Surface.IdealTriangulation.orientationMatrix`: the orientation matrix of an ideal
  triangulation, with rows and columns indexed by the edges.
* `Surface.orientationMatrix side`: the signed count of pairs of corners beneath it, for any
  labelling `side : F → Fin 3 → E` of the sides of finitely many triangles.
* `Surface.IdealTriangulation.exchangeMatrix`: the exchange matrix of an ideal triangulation, with
  rows indexed by all the edges and columns indexed by the edges that are not boundary edges.
-/

namespace Surface

open Classical in
/-- The signed count of pairs of corners of a labelling `side : F → Fin 3 → E` of the sides of
finitely many triangles, each read counterclockwise.  A corner `(g, m)` is followed
counterclockwise around its vertex by the corner `(f, k)` whose side `k`, which starts at the
vertex, is glued to the side `m + 2` of `g`, which ends there.  The entry at the edges `i`, `j`
is the sum, over the pairs of corners `c`, `c'` with `c'` reached from `c` by going
counterclockwise through zero or more corners, of `1` when `i` is the side that starts at `c` and
`j` the side that ends at `c'`, minus `1` when `j` is the side that starts at `c` and `i` the
side that ends at `c'`.  For the labelling of an ideal triangulation this is its orientation
matrix, `Surface.IdealTriangulation.orientationMatrix`. -/
noncomputable def orientationMatrix {F E : Type*} [Fintype F] (side : F → Fin 3 → E) :
    Matrix E E ℤ :=
  Matrix.of fun i j => ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
    if Relation.ReflTransGen (fun p q => CornerGlued side q p) c c' then
      ((if side c.1 c.2 = i ∧ side c'.1 (c'.2 + 2) = j then 1 else 0) -
        (if side c.1 c.2 = j ∧ side c'.1 (c'.2 + 2) = i then 1 else 0))
    else 0

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-- The *orientation matrix* `Λ^Δ` of an ideal triangulation `T` all of whose vertices lie on the
boundary of the surface, with rows and columns indexed by the edges of `T`.  Its entry at the
edges `i`, `j` is the number of pairs of an end of `i` and an end of `j` at a common vertex such
that the end of `i` is clockwise of the end of `j`, minus the number of such pairs with the end
of `j` clockwise of the end of `i`.  The matrix is skew-symmetric.

The corners at a vertex on the boundary form a chain, each corner being followed
counterclockwise by the next one.  The ends at the vertex are, in counterclockwise order, the
sides that start at the corners of the chain, followed by the side that ends at its last corner.
So a pair of ends at one vertex, the first clockwise of the second, is the same as a pair of
corners `c`, `c'` with `c'` reached from `c` by going counterclockwise through zero or more
corners: the first end is the side that starts at `c` and the second the side that ends at `c'`.
The matrix is therefore the signed count of pairs of corners `Surface.orientationMatrix` of the
labelling of the sides of the faces of `T`.

Convention: the sides `0, 1, 2` of a face are listed counterclockwise, as in `Surface.IdealTriangulation`; a vertex in the interior (a puncture, outside the source's setting), where the corners form a cycle and every pair of ends is counted both ways, contributes zero.

See more: muller-skein-cluster-marked-surfaces p.22
See more: muller-skein-cluster-marked-surfaces p.23 -/
noncomputable def orientationMatrix (T : IdealTriangulation S F E) : Matrix E E ℤ :=
  Surface.orientationMatrix T.side

variable [DecidableEq E]

/-- The *exchange matrix* of the ideal triangulation `T`: its rows are indexed by all the edges
of `T`, its columns by the edges that are not boundary edges, and its entry at the edge `i` and
the non-boundary edge `j` is the entry of the skew-adjacency matrix of `T` at `i`, `j`.  This is
the matrix `B^Δ = Q^Δ ∘ ι` of the seed that a triangulation gives in the cluster algebra of a
marked surface, where `ι` is the inclusion of the lattice of the non-boundary edges.

Convention: punctures, which lie outside the setting of the source, are allowed, with the same count of ends; the folded side of a self-folded triangle then has only zero entries, unlike in the matrix of Fomin, Shapiro and Thurston.

See more: muller-skein-cluster-marked-surfaces p.30 -/
def exchangeMatrix (T : IdealTriangulation S F E) :
    Matrix E {e : E // ¬ T.IsBoundaryEdge e} ℤ :=
  T.skewAdjacency.submatrix id Subtype.val

end IdealTriangulation

end Surface
