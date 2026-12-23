import Canon.Lemmas.Jordan.Components
import Mathlib.Geometry.Polygon.Basic

/-!
# Ears of plane polygons

A vertex of a simple closed polygon is an ear when the polygon can be cut along the segment that
joins its two neighbours: the open segment runs inside the polygon, and the triangle of the vertex
and its neighbours is cut off.  Meisters' two ears theorem says that a simple polygon with at least
four vertices has two ears whose triangles have no inner point in common.

Polygons are Mathlib's `Polygon ℂ n`, with vertices numbered by `Fin n` and sides from each vertex
to the next one in the cyclic order.
-/

namespace Published2.PlanePolygon

variable {n : ℕ}

/-- The corner triangle of a plane polygon at the vertex with number `i`: the closed triangle whose
corners are this vertex and its two neighbours, the vertex before it and the vertex after it in the
cyclic order.  It is a segment or a point when these three points lie on a line.

See more: standard textbooks -/
def cornerTriangle (P : Polygon ℂ n) (i : Fin n) : Set ℂ :=
  convexHull ℝ {P ((finRotate n).symm i), P i, P (finRotate n i)}

/-- The vertex with number `i` of a simple plane polygon is an **ear** if the open segment between
its two neighbours runs inside the polygon, that is, in the bounded part of the complement of the
boundary.  Then the corner triangle at this vertex can be cut off along the segment.

Convention: the condition is written for every closed polygon, inside being the union of the bounded components of the complement of the boundary; ears are the vertices of simple polygons with it.

See more: standard textbooks -/
def IsEar (P : Polygon ℂ n) (i : Fin n) : Prop :=
  openSegment ℝ (P ((finRotate n).symm i)) (P (finRotate n i)) ⊆ Jordan.inside (P.boundary ℝ)

end Published2.PlanePolygon
