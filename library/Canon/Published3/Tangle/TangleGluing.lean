/-
Tangles in the unit ball: links made of two of them, and homeomorphisms that extend over one.
-/
import Canon.Published3.Topology.SphereDouble

/-!
# Gluing tangles along their boundary spheres

The 3-sphere is the union of two balls, its closed hemispheres.  Two tangles with the same end
points form a link in it, one in each hemisphere; for two trivial tangles, which are the images of
standard arcs under homeomorphisms of the ball, this is a bridge presentation or plat of the link.
The link type does not change when one of the tangles is glued in by a homeomorphism of the boundary
sphere that extends over the tangle.

Tangles are given as subsets of the closed unit ball, in any dimension.

## Main definitions

* `Published3.tangleUnion T₁ T₂`: the subset of the sphere with `T₁` in its upper and `T₂` in its
  lower hemisphere.
* `Published3.ExtendsOverTangle T h`: the homeomorphism `h` of the boundary of the ball extends to a
  homeomorphism of the ball that preserves the tangle `T`.
-/

open Metric

namespace Published3

/-- The **union of two tangles** `T₁` and `T₂` in the sphere, subsets of the closed unit ball of
`ℝⁿ` that meet its boundary in the same points: the subset of the unit sphere of `ℝⁿ⁺¹` made of the
copy of `T₁` in the upper hemisphere and the copy of `T₂` in the lower one.  Both hemispheres are
identified with the ball by the projection that forgets the last coordinate.  If both tangles are
trivial, this is a bridge presentation of a link, the plat that they form.

Original citation: Birman, Braids, Links, and Mapping Class Groups.
See more: standard notion (Meier, Zupan, Bridge trisections of knotted surfaces in S^4, arXiv:1507.08370,
Section 2.1)
Convention: the upper hemisphere is the one where the last coordinate is `≥ 0`; a tangle is any subset of a ball of any dimension, in the source a family of arcs in the ball of dimension three; the two subsets need not have the same end points, which the source asks for. -/
def tangleUnion {n : ℕ} (T₁ T₂ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  {x | 0 ≤ x.1 (Fin.last n) ∧ sphereFold x ∈ T₁ ∨ x.1 (Fin.last n) ≤ 0 ∧ sphereFold x ∈ T₂}

/-- The homeomorphism `h` of the boundary sphere of the closed unit ball **extends over the tangle**
`T`, a subset of the ball: it is the restriction of a homeomorphism of the ball that maps `T` onto
itself.

See more: standard notion (J. R. Goldman and L. H. Kauffman, Rational tangles)
Convention: the ball may have any dimension and `T` may be any subset of it, in the source the two unknotted arcs of the trivial tangle; the homeomorphism need not preserve the orientation, the order of the arcs or their directions. -/
def ExtendsOverTangle {E : Type*} [SeminormedAddCommGroup E] (T : Set (closedBall (0 : E) 1))
    (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : Prop :=
  ∃ H : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1,
    (∀ x : sphere (0 : E) 1, (H ⟨x, sphere_subset_closedBall x.2⟩ : E) = h x) ∧ H '' T = T

end Published3
