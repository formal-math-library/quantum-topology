/-
Orthogonal circle patterns that are invariant under a group.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Published3.Hyperbolic.CirclePattern

/-!
# Circle patterns that are invariant under a group

A pattern of circles on a closed hyperbolic surface lifts to the universal cover of the surface, and
so gives a pattern of circles in the upper half of the sphere at infinity of hyperbolic 3-space that
is invariant under the group of the surface.

## Main definition

* `Published3.Hyperbolic.IsInvariantCirclePattern G φ P`: the planes `P` form an orthogonal circle
  pattern with the graph `G` that is invariant under the group acting by `φ`.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The orthogonal circle pattern `P` with the graph `G` is **invariant under the group** `Γ`, which
acts on the vertices of the graph, and by the homomorphism `φ` on hyperbolic 3-space: the isometry
`φ g` preserves the orientation of hyperbolic space, and it takes the plane of a vertex `v` to that
of the vertex `g • v`, the positive side to the positive side.

For a triangulation of a closed surface let `G` be the graph of the vertices and triangles of the
lifted triangulation of the universal cover, each triangle joined with its three vertices.  Then the
fundamental group `Γ` of the surface acts on `G`, and by the hyperbolic structure of the surface it
acts on hyperbolic space as a Fuchsian group.

See more: thurston-gt3m-notes p.354
Convention: the group need not be Fuchsian, and its action on the graph and on hyperbolic space need not be faithful. -/
structure IsInvariantCirclePattern {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V)
    (φ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (P : V → OrientedPlane) : Prop
    extends IsCirclePattern G P where
  /-- The group preserves the orientation. -/
  mem_orientationPreserving : ∀ g, φ g ∈ orientationPreserving
  /-- The planes move with the group: the signed distance to them is invariant. -/
  side_smul : ∀ g v p, (P (g • v)).side (φ g p) = (P v).side p

end Published3.Hyperbolic
