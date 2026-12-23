/-
Orthogonal representations of plane graphs.
-/
import Canon.CombinatorialMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Orthogonal representations

In an orthogonal drawing of a plane graph every edge is a chain of horizontal and vertical
segments.  The shape of the drawing, without the lengths of the segments, is given by the angles
between neighbouring edges at the vertices and by the bends along the edges, all of them multiples
of a right angle.  These data come from a drawing exactly when the angles at every vertex add up to
a full turn and the boundary of every face turns through a full turn, to the left for the bounded
faces and to the right for the unbounded one, when it is run through with the face on the left.

## Main definitions

* `Published3.faceTurn M angle bends f`: the number of quarter turns to the left made by the
  boundary of the face `f`.
* `Published3.IsOrthogonalRepresentation M outer angle bends`: the angles and the bends are an
  orthogonal representation of the plane graph `M` with unbounded face `outer`.
-/

namespace Published3

variable {D V E F : Type*} [Fintype D]

/-- The number of quarter turns to the left made by the boundary of the face `f`, run through with
the face on the left.  At the corner at which the dart `d` starts, with the angle of `angle d` right
angles in the face, the boundary makes `2 - angle d` quarter turns.  Along `d` it makes a quarter
turn to the left at every entry `false` of `bends d`, where the angle in the face is a right one,
and a quarter turn to the right at every entry `true`, where it is three right angles. -/
def faceTurn [DecidableEq F] (M : CombinatorialMapB D V E F) (angle : D → ℕ) (bends : D → List Bool)
    (f : F) : ℤ :=
  ∑ d with M.face d = f,
    (2 - (angle d : ℤ) + (bends d).count false - (bends d).count true)

/-- An **orthogonal representation** of a plane graph, which is a connected combinatorial map `M` of
genus zero with the unbounded face `outer`.  It gives the shape of a drawing whose edges are chains
of horizontal and vertical segments.

* `angle d` is the angle, in right angles, from the dart `d` counterclockwise to the next dart at
  the same vertex.  It is positive, and the angles at a vertex add up to four right angles.
* `bends d` lists the bends that one meets along `d`: `false` for a turn to the left and `true` for
  a turn to the right.  From the other end of the edge one meets them in the opposite order, with
  left and right exchanged.
* The boundary of a face, with the face on the left, makes four quarter turns to the left if the
  face is bounded, and four quarter turns to the right for the unbounded face.

Original citation: Tamassia, On embedding a graph in the grid with the minimum number of bends.
See more: Di Giacomo, Liotta and Montecchiani, Sketched representations and orthogonal planarity of
bounded treewidth graphs, arXiv:1908.05015, Definition 1 (after Tamassia, 1987)
Convention: faces lie to the left of their boundary; angles are counted in right angles. -/
structure IsOrthogonalRepresentation [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (outer : F) (angle : D → ℕ) (bends : D → List Bool) :
    Prop where
  hasGenus_zero : M.HasGenus 0
  angle_pos : ∀ d, 0 < angle d
  sum_angle : ∀ v, ∑ d with M.vert d = v, angle d = 4
  bends_flip : ∀ d, bends (M.flip d) = (bends d).reverse.map not
  faceTurn_eq : ∀ f, faceTurn M angle bends f = if f = outer then -4 else 4

end Published3
