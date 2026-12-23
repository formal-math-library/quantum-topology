/-
The bracket of a Lie superalgebra as a map from its tensor square.
-/
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The bracket as a map from the tensor square

The bracket of a Lie superalgebra `g` is bilinear, so it is a linear map `g ⊗ g → g`. This map
commutes with the actions of the even part of `g` on both sides.

## Main definitions

* `Published2.LieSuper.bracketHom g`: the linear map `x ⊗ y ↦ [x, y]`.
-/

namespace Published2.LieSuper

open TensorProduct

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **bracket** of the Lie superalgebra `g` as the linear map `g ⊗ g → g` that sends `x ⊗ y` to
`[x, y]`. It is a homomorphism of modules over the even part of `g`, which acts on `g` by the
bracket and on `g ⊗ g` by the Leibniz rule.

See more: standard textbooks -/
def bracketHom (g : LieSuperalgebraB R L) : L ⊗[R] L →ₗ[R] L :=
  TensorProduct.lift g.bracket

end Published2.LieSuper
