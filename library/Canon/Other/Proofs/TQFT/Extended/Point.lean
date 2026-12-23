import Canon.Other.Proofs.TQFT.Extended.Cylinder
import Canon.Other.Proofs.TQFT.Extended.OneBordism

/-!
# The signed point

The object of the extended bordism bicategory consisting of one point with a given sign. For
`ε = ℤˣ` the signs `1` and `-1` give the positive and the negative point.
-/

noncomputable section

namespace Canon

/-- The one-point object with sign `a`, placed at the origin of `ℓ²`.


-/
def BordismPoints.point {ε : Type*} [InvolutiveNeg ε] (a : ε) : BordismPoints ε where
  toSubmanifold := .ofFinite (Set.finite_singleton 0) fun _ ↦ a
  isCompact := isCompact_singleton

end Canon
