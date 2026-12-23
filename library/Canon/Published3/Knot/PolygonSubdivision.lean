/-
Subdivisions of simple closed polygons.
-/
import Canon.Knot.Polygonal

/-!
# Subdivision of a polygon

A simple closed polygon is subdivided by putting new vertices on its edges.  The polygon stays the
same set of points; only the list of its vertices grows.

## Main definition

* `Published3.Knot.IsSubdivision v w`: the polygon with the vertices `w 0, …, w m` is a subdivision
  of the polygon with the vertices `v 0, …, v n`.
-/

namespace Published3.Knot

open _root_.Knot

/-- The simple closed polygon with the vertices `w 0, …, w m` is a *subdivision* of the simple
closed polygon with the vertices `v 0, …, v n`: the two polygons have the same points, and every
vertex of the second one is a vertex of the first.  So every edge of the first polygon is a part of
an edge of the second.

See more: hass-lagarias-pippenger-complexity p.2
Convention: a polygon is given by its vertices in order, in any real vector space; a subdivision may start at another vertex and run in the other direction. -/
def IsSubdivision {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ} (v : Fin (n + 1) → E)
    (w : Fin (m + 1) → E) : Prop :=
  Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
    Set.InjOn (polygonPath w) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
    polygonPath w '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) =
      polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
    Set.range v ⊆ Set.range w

end Published3.Knot
