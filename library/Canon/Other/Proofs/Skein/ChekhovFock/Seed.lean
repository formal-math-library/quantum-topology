import Canon.Other.Proofs.Skein.ChekhovFock.Gluing
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card

/-!
# The matrices of the cluster seed of a triangulation

For a triangulation without vertices in the interior of the surface, the exchange matrix and the
orientation matrix of Muller's quantum seed, read off from the gluing data.
-/

namespace Canon.TriangleGluing

variable {E F : Type*}

/--
The interior edges of a triangulation, which index the mutable variables of its seed.


-/
noncomputable def interiorEdges [Fintype E] (G : TriangleGluing E F) : Finset E :=
  (Set.toFinite {e | G.IsInteriorEdge e}).toFinset

/--
The exchange matrix of the seed of a triangulation: the skew adjacency matrix of Muller, in which
an end of `x` immediately clockwise to an end of `y` counts `-1`, restricted to interior columns.




-/
noncomputable def clusterExchangeMatrix [Fintype E] (G : TriangleGluing E F) :
    Matrix E G.interiorEdges ℤ :=
  fun i j => -G.skewAdjacency i j

/-- The corner `c'` follows the corner `c` anticlockwise about their common vertex, where a corner
`(f, n)` lies between side `n + 1` and, anticlockwise, side `n` of the face `f`: it is across the
edge on side `n`. -/
def NextCorner (G : TriangleGluing E F) (c c' : F × Fin 3) : Prop :=
  G.side c'.1 (c'.2 + 1) = G.side c.1 c.2 ∧ (c'.1, c'.2 + 1) ≠ c

/-- The number of pairs of ends of `i` and of `j` at one vertex with the end of `i` first when one
turns anticlockwise inside the surface: pairs of corners, the second reached from the first by
turning anticlockwise, that begin with `i` and end with `j`. -/
noncomputable def fanCount (G : TriangleGluing E F) (i j : E) : ℕ :=
  {p : (F × Fin 3) × (F × Fin 3) | Relation.ReflTransGen G.NextCorner p.1 p.2 ∧
    G.side p.1.1 (p.1.2 + 1) = i ∧ G.side p.2.1 p.2.2 = j}.ncard

/--
The orientation matrix of a triangulation: each pair of ends of two edges at a vertex on the
boundary counts `+1` when the end of the first edge is clockwise to that of the second, that is
first anticlockwise, and `-1` in the opposite case.




-/
noncomputable def orientationMatrix (G : TriangleGluing E F) : Matrix E E ℤ :=
  Matrix.of fun i j => (G.fanCount i j : ℤ) - G.fanCount j i

end Canon.TriangleGluing
