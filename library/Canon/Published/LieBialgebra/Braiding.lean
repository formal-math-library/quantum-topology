/-
The braiding of the Drinfeld category of a Lie bialgebra, after P. Etingof and D. Kazhdan.
-/
import Canon.Lemmas.Links.LieBialgebra.CasimirHom
import Canon.Published.LieBialgebra.DrinfeldCategory

/-!
# The braiding of the Drinfeld category

The tensor product of two objects `X` and `Y` of the Drinfeld category of a Lie bialgebra is that of
their Drinfeld–Yetter modules. The braiding is the isomorphism `X ⊗ Y ≅ Y ⊗ X` given by the series
`exp(ℏ Ω / 2)`, followed by the flip.

## Main definitions

* `Published.LieBialgebra.DrinfeldCategory.tensorObj`: the tensor product of two objects.
* `Published.LieBialgebra.DrinfeldCategory.braiding`: the braiding.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published.LieBialgebra.DrinfeldCategory

open DrinfeldYetterModule

universe v

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}

/-- The tensor product of two objects of the Drinfeld category: the tensor product of their
Drinfeld–Yetter modules.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6 -/
def tensorObj (X Y : DrinfeldCategory.{v} B) : DrinfeldCategory.{v} B where
  carrier := X.carrier ⊗[R] Y.carrier
  str := X.str.tensor Y.str

/-- The braiding of the Drinfeld category: the isomorphism `X ⊗ Y ≅ Y ⊗ X` given by the series
`exp(ℏ Ω / 2)`, followed by the flip.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6 -/
def braiding [Algebra ℚ R] (X Y : DrinfeldCategory.{v} B) : X.tensorObj Y ≅ Y.tensorObj X where
  hom := ⟨braidHom X.str Y.str, isHom_braidHom X.str Y.str⟩
  inv := ⟨braidInv X.str Y.str, isHom_braidInv X.str Y.str⟩
  hom_inv_id := Hom.ext (braidInv_comp_braidHom X.str Y.str)
  inv_hom_id := Hom.ext (braidHom_comp_braidInv X.str Y.str)

end Published.LieBialgebra.DrinfeldCategory

end
