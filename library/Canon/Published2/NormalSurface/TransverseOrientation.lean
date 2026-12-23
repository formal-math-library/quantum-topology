/-
Transverse orientations of patterns of arcs on the triangles of a complex.
-/
import Canon.Export.Knot.NormalPattern

/-!
# Transverse orientations of arc patterns

A normal surface in a triangulated 3-manifold traces on the triangles a pattern of arcs, an
`Export.ArcPattern`.  A transverse orientation of the surface, that is, a consistent choice of one
of its two sides, is seen on the pattern: it gives at every point where the surface crosses an edge
one of the two directions of that edge, and it fits together along every arc.

## Main definitions

* `Published2.NormalSurface.IsTransverseOrientation P c`: the directions `c` at the points of the
  pattern `P` are a transverse orientation of `P`.
-/

namespace Published2.NormalSurface

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- A **transverse orientation** (coorientation) of a pattern `P` of arcs on the triangles of a
complex: a choice of one of the two sides of the pattern at each of its points, the same all along
every arc.  A point `x` of the pattern lies on an edge and separates its two ends; the chosen side
is the one of the end `c x`.  An arc that joins two sides of a triangle cuts off their common corner
`v`, so its two ends choose the same side of it when both or neither of them point to `v`.  An arc
with both ends on one side of the triangle cuts off the part of this side between them, so its ends
choose the same side of it when they point in opposite directions.

See more: standard textbooks
Convention: a side of the pattern at a point is named by the end of the edge that lies on it; `c` is a function on all pairs of an edge and a place, and its values off the pattern carry no condition. -/
structure IsTransverseOrientation (P : Export.ArcPattern K) (c : Finset V × ℤ → V) : Prop where
  /-- At each point one of the two ends of its edge is chosen. -/
  mem : ∀ x ∈ P.points, c x ∈ x.1
  /-- The ends of an arc round the corner `v` of a triangle both point to `v`, or neither does. -/
  corner : ∀ F x v, Export.IsRimPoint K P.points F x → (P.partner F x).1 ≠ x.1 →
    v ∈ x.1 → v ∈ (P.partner F x).1 → (c x = v ↔ c (P.partner F x) = v)
  /-- The ends of an arc that returns to the same side of a triangle point in opposite
  directions. -/
  returning : ∀ F x, Export.IsRimPoint K P.points F x → (P.partner F x).1 = x.1 →
    c (P.partner F x) ≠ c x

end Published2.NormalSurface
