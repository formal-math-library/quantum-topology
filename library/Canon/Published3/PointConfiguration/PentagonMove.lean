/-
Pentagon moves on sequences of triangulations of a planar point configuration.
-/
import Canon.Published3.PointConfiguration.ConvexPolygon
import Mathlib.Data.Set.Insert

/-!
# Pentagon moves

A convex pentagon has five triangulations, one for each corner: the two diagonals from this corner
divide it into three triangles.  A flip of a diagonal leads from the triangulation at a corner to
those at the two opposite corners, so the five triangulations form a cycle of five flips.

## Main definitions

* `Published3.PointConfiguration.pentagonFan`: the triangulations of a pentagon.
* `Published3.PointConfiguration.IsPentagonMove`: three consecutive flips in a pentagon are replaced
  by the other two.
-/

namespace Published3.PointConfiguration

variable {J E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The three triangles into which the pentagon with the corners `v 0, …, v 4` is divided by the two
diagonals from the corner `v i`. -/
def pentagonFan (v : Fin 5 → J) (i : Fin 5) : Set (Set J) :=
  {{v i, v (i + 1), v (i + 2)}, {v i, v (i + 2), v (i + 3)}, {v i, v (i + 3), v (i + 4)}}

/-- The sequence `s'` of triangulations arises from the sequence `s` by a **pentagon move**, the
triangulations of each of them being related by flips.  Somewhere `s` makes three consecutive flips
among the five triangulations of a convex pentagon, with the other triangles `X` unchanged, and `s'`
makes the two flips that complete these to a cycle.  Before and after, the two sequences agree.

See more: ghrs-1-efficient-triangulations p.40
Convention: the points `p` lie in a plane, and a triangulation is given by the label sets of its triangles; the definition makes sense for all sequences of such collections. -/
def IsPentagonMove (p : J → E) (s s' : List (Set (Set J))) : Prop :=
  ∃ (v : Fin 5 → J) (X : Set (Set J)) (l r : List (Set (Set J))),
    IsConvexPolygon (p ∘ v) ∧ (∀ i, Disjoint X (pentagonFan v i)) ∧
      s = l ++ [X ∪ pentagonFan v 0, X ∪ pentagonFan v 2, X ∪ pentagonFan v 4,
        X ∪ pentagonFan v 1] ++ r ∧
      s' = l ++ [X ∪ pentagonFan v 0, X ∪ pentagonFan v 3, X ∪ pentagonFan v 1] ++ r

end Published3.PointConfiguration
