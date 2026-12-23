/-
Orthogonal polygons.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Polygon.Basic

/-!
# Orthogonal polygons

## Main definition

* `Published3.IsOrthogonalPolygon p`: the edges of the polygon `p` are horizontal and vertical in
  turn.
-/

namespace Published3

/-- A polygon in the plane is **orthogonal** if its edges are horizontal and vertical in turn: one
of any two edges that meet in a vertex is horizontal, the other is vertical, and neither of them is
a point.

See more: J. O'Rourke, Art Gallery Theorems and Algorithms (1987), Section 2.1
Convention: a polygon has at least one vertex; wider: it may intersect itself. -/
def IsOrthogonalPolygon {n : ℕ} (p : Polygon (ℝ × ℝ) n) : Prop :=
  n ≠ 0 ∧ p.HasNondegenerateEdges ∧ ∀ i,
    (p i).1 = (p (finRotate n i)).1 ∧ (p (finRotate n i)).2 = (p (finRotate n (finRotate n i))).2 ∨
    (p i).2 = (p (finRotate n i)).2 ∧ (p (finRotate n i)).1 = (p (finRotate n (finRotate n i))).1

end Published3
