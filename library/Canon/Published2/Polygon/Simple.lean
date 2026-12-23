import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Polygon.Basic

/-!
# Simple polygons

A knot or link of piecewise linear topology, and a polygonal Jordan curve, is given by the vertices
of a closed polygon, listed in order.  The polygon is simple when it does not cross or touch itself.

Polygons are Mathlib's `Polygon P n`: `n` points of an affine space, numbered by `Fin n`, with an
edge from each vertex to the next one and from the last one back to the first.
-/

namespace Published2.Polygon

/-- A closed polygon, given by its vertices in order, is **simple** if it does not meet itself: it
has at least three vertices, no two of them coincide, and different edges meet at most in a common
end point.

See more: hass-lagarias-pippenger-complexity p.2
See more: hass-lagarias-pippenger-complexity p.3 -/
structure IsSimple {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}
    (p : Polygon P n) : Prop where
  /-- There are at least three vertices. -/
  three_le : 3 ≤ n
  /-- The vertices are distinct. -/
  injective : Function.Injective p.vertices
  /-- A common point of two edges is an end point of each of them. -/
  inter_subset : ∀ i j, i ≠ j →
    p.edgeSet ℝ i ∩ p.edgeSet ℝ j ⊆ {p i, p (finRotate n i)} ∩ {p j, p (finRotate n j)}

end Published2.Polygon
