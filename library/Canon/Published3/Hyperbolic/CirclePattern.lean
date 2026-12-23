/-
Families of planes of hyperbolic 3-space that meet only orthogonally, in the pattern of a graph.
-/
import Canon.Published3.Hyperbolic.OrientedPlane
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Orthogonal circle patterns

A circle of the boundary `ℂ ∪ {∞}` of hyperbolic 3-space is the boundary of a plane, and a disc that
it bounds is the boundary of a half-space. Two circles are orthogonal or tangent as their planes are
orthogonal or tangent at infinity.

* `Published3.Hyperbolic.IsCirclePattern G P`: the circles of the vertices of the graph `G` are
  orthogonal for neighbours, and bound disjoint discs for other vertices.
-/

namespace Published3.Hyperbolic

/-- A family of oriented planes `P v` of hyperbolic 3-space, indexed by the vertices of a graph `G`,
is an **orthogonal circle pattern** with the graph `G` if the planes of neighbours are orthogonal
and the closed half-spaces on the negative sides of the planes of any two other vertices are
disjoint. The circles at infinity of the planes are then orthogonal for neighbours, and the discs at
infinity of the half-spaces are disjoint, or tangent, for other vertices.

For a triangulated sphere, let the vertices of `G` be the vertices and the triangles of the
triangulation, each triangle joined with its three vertices. Then the circles of the vertices are a
circle packing with the triangulation as its nerve, and the circle of a triangle is orthogonal to
three circles of the packing that are tangent to each other.

See more: thurston-gt3m-notes p.350; thurston-gt3m-notes p.351
Convention: a circle is given by the plane of hyperbolic 3-space that it bounds. The circles of two vertices that are not neighbours may be tangent, as those are in the source that meet at an ideal vertex. -/
structure IsCirclePattern {V : Type*} (G : SimpleGraph V) (P : V → OrientedPlane) : Prop where
  /-- The planes of neighbours are orthogonal: so are their normal vectors. -/
  orthogonal : ∀ ⦃v w⦄, G.Adj v w → (P v).lorentzProduct (P w) = 0
  /-- No point is on the negative side, or on the plane, of two vertices that are not neighbours. -/
  disjoint : ∀ ⦃v w⦄, v ≠ w → ¬G.Adj v w → ∀ p, 0 < (P v).side p ∨ 0 < (P w).side p

end Published3.Hyperbolic
