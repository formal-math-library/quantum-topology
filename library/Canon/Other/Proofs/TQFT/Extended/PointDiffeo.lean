import Canon.Other.Proofs.TQFT.Extended.Diffeomorphism
import Canon.Other.Proofs.TQFT.Extended.MooreBordism

/-!
# Sign-preserving bijections of point sets

The isomorphisms of objects of the bordism bicategory: bijections between the points which keep the
signs.

## Main definitions

* `BordismPoints.DiffeoRep X X'`: representatives of sign-preserving bijections.
-/

open Set

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε]

namespace BordismPoints

/-- A representative of a sign-preserving bijection from the points of `X` to those of `X'`: a
pair of functions on `ℓ²` that restrict to mutually inverse signed maps of the points.

-/
structure DiffeoRep (X X' : BordismPoints ε) where
  /-- The map. -/
  toFun : BordismAmbient → BordismAmbient
  /-- The inverse map. -/
  invFun : BordismAmbient → BordismAmbient
  isSignedMap_toFun : IsSignedMap toFun X.toSubmanifold X'.toSubmanifold
  isSignedMap_invFun : IsSignedMap invFun X'.toSubmanifold X.toSubmanifold
  left_inv : LeftInvOn invFun toFun X.toSubmanifold.carrier
  right_inv : LeftInvOn toFun invFun X'.toSubmanifold.carrier

end BordismPoints

end Canon
