import Canon.Other.Proofs.Knot.Sphere.Tame
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume

/-!
# Hyperbolic knots

A knot in the 3-sphere is hyperbolic when its complement is, with finite volume.
-/

noncomputable section

namespace Canon

/-- A hyperbolic knot: a tame knot in the 3-sphere whose complement carries a complete hyperbolic
structure of finite volume.

-/
def IsHyperbolicKnot (K : Set SphereThree) : Prop :=
  IsTameKnot K ∧ IsFiniteVolumeHyperbolicThreeManifold ↥Kᶜ

end Canon
