/-
Dehn twists along simple closed curves, as homeomorphisms.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Dehn twists as homeomorphisms

A surface is cut open along a simple closed curve, one of the two sides is turned once around, and
the sides are glued again. In an annulus about the curve this is a homeomorphism which is the
identity on both boundary circles, so it extends to the surface by the identity.

## Main definition

* `Published3.IsDehnTwistAlong a f`: the homeomorphism `f` is a Dehn twist along the curve `a`.
-/

namespace Published3

/-- The homeomorphism `f` of the surface `X` is a **Dehn twist along the simple closed curve** `a`:
there is an embedded annulus `A : [0, 1] × S¹ → X` with the core `a`, that is `A (1/2, z) = a z`,
such that `f` turns the circle at the height `t` of the annulus by the angle `2 π t`,
`f (A (t, z)) = A (t, exp (2 π i t) z)`, and fixes all points outside the annulus.

See more: paris-braid-groups-artin p.40
Convention: `f` is the homeomorphism itself, not its class up to isotopy; marked points are taken out of `X`; the annulus need not preserve an orientation, so the twists in both directions count; the curve may bound a disc, where the source takes essential circles. -/
def IsDehnTwistAlong {X : Type*} [TopologicalSpace X] (a : Circle → X) (f : X ≃ₜ X) : Prop :=
  ∃ A : unitInterval × Circle → X, Topology.IsEmbedding A ∧
    (∀ z, A (⟨1 / 2, unitInterval.div_mem zero_le_one zero_le_two one_le_two⟩, z) = a z) ∧
    (∀ t z, f (A (t, z)) = A (t, Circle.exp (2 * Real.pi * t) * z)) ∧
    ∀ x ∉ Set.range A, f x = x

end Published3
