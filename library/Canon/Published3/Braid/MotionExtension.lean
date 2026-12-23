/-
Motions of points that extend to a continuous family of homeomorphisms of the surface.
-/
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Braids as motions that carry the surface along

A braid can be seen as a motion of distinct points of the plane, or of another surface: a path in
the space of configurations.  If the points pull their surroundings along, the motion extends to a
continuous family of homeomorphisms of the surface, which starts at the identity.  The last
homeomorphism of the family represents the braid as a mapping class.

## Main definition

* `Published3.ExtendsMotion A b φ`: the family `φ` of homeomorphisms extends the motion `b` and
  keeps the points of `A` fixed.
-/

open unitInterval

namespace Published3

variable {ι X : Type*} [TopologicalSpace X]

/-- The self-homeomorphisms `φ t` of the surface `X`, for `0 ≤ t ≤ 1`, *extend the motion* `b` of
distinct points of `X`, with the points of `A` at rest: they form a continuous family which starts
at the identity, every `φ t` fixes the points of `A`, and `φ t` carries the position `b 0 k` of the
`k`-th point at the time `0` to its position `b t k` at the time `t`.  For a motion in the plane one
takes the empty set `A`, or the sphere `X` with `A = {∞}`; for a motion in a disc `A` is the
boundary circle.

See more: rolfsen-tutorial-braid-groups p.7
See more: paris-braid-groups-artin p.10
Convention: any topological space and any index set of points are allowed; a family of homeomorphisms is continuous when the position `φ t x` depends continuously on `t` and `x` together. -/
structure ExtendsMotion (A : Set X) (b : C(I, TopCat.configurationSpace ι X)) (φ : I → X ≃ₜ X) :
    Prop where
  /-- The position of a point depends continuously on the time and on the point. -/
  continuous : Continuous fun p : I × X => φ p.1 p.2
  /-- The family starts at the identity. -/
  zero : φ 0 = Homeomorph.refl X
  /-- The points of `A` stay at rest. -/
  apply_of_mem : ∀ t, ∀ a ∈ A, φ t a = a
  /-- The moving points are carried along. -/
  apply_zero : ∀ t k, φ t ((b 0).1 k) = (b t).1 k

end Published3
