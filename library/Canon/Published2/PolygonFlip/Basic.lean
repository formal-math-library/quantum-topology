/-
Diagonal flips of triangulations of a polygon.
-/
import Canon.Lemmas.Links2.PolygonTriangulation

/-!
# Diagonal flips of triangulations of a polygon

A triangulation of a convex polygon is a maximal set of diagonals no two of which cross
(`PolygonTriangulation`). A flip exchanges one of them for another one.

## Main definitions

* `Published2.PolygonFlip.flip`: the triangulation obtained by flipping a diagonal.
* `Published2.PolygonFlip.IsFlip`: two triangulations differ by a flip.
* `Published2.PolygonFlip.triangles`: the triangles of a triangulation.
-/

namespace Published2.PolygonFlip

variable {n : ℕ}

/-- The triangulation obtained from the triangulation `T` of a polygon by the **diagonal flip** at
its diagonal `d`: removing `d` leaves a quadrilateral, and the other diagonal of the quadrilateral
is added. So the new triangulation consists of all diagonals other than `d` that cross no diagonal
of `T`, with the possible exception of `d` itself.

See more: ghrs-1-efficient-triangulations p.32
Convention: nothing changes if `d` is not a diagonal of `T`. -/
def flip (T : PolygonTriangulation n) (d : PolygonDiagonal n) : PolygonTriangulation n where
  diagonals := {e | e ≠ d ∧ ∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f}
  noncrossing := flipDiagonals_noncrossing d
  maximal := flipDiagonals_maximal d

/-- The triangulation `T'` is obtained from `T` by a diagonal flip at one of the diagonals of `T`.

See more: ghrs-1-efficient-triangulations p.32 -/
def IsFlip (T T' : PolygonTriangulation n) : Prop :=
  ∃ d ∈ T.diagonals, flip T d = T'

/-- The triangles into which the diagonals of `T` cut the polygon, each given by the set of its
three vertices: any two of them are neighbours on the polygon or joined by a diagonal of `T`.

See more: standard textbooks -/
def triangles (T : PolygonTriangulation n) : Finset (Finset (Fin (n + 3))) :=
  {t | t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → T.IsEdge a b}

end Published2.PolygonFlip
