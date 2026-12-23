import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA1
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2

/-!
# The composite of monoidal homomorphisms

The composite of two monoidal homomorphisms of monoidal bicategories, without braidings.

## Main definitions

* `FurtherNotions.compHomomorphism H K`: first `H`, then `K`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace FurtherNotions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {MB : MonoidalBicategory M}
  {MB' : MonoidalBicategory M'} {MB'' : MonoidalBicategory M''}

/-- The composite of two monoidal homomorphisms, first `H` and then `K`: the composite of the
underlying homomorphisms, with the cells of `K` pasted to the images under `K` of those of `H`. -/
def compHomomorphism (H : MonoidalHomomorphism MB MB') (K : MonoidalHomomorphism MB' MB'') :
    MonoidalHomomorphism MB MB'' where
  toPseudofunctor := H.toPseudofunctor.comp K.toPseudofunctor
  χ := SymBicatComp.compChi H.χ K.χ
  ι := SymBicatComp.compIota (K := K.toPseudofunctor) H.ι K.ι
  ω := SymBicatComp.compOmega H.χ K.χ H.ω K.ω
  ω_naturality := SymBicatComp.law_ω_naturality H.toMonoidalHomomorphismData
    K.toMonoidalHomomorphismData
  γ := SymBicatComp.compGamma H.χ K.χ H.γ K.γ
  γ_naturality := SymBicatComp.law_γ_naturality H.toMonoidalHomomorphismData
    K.toMonoidalHomomorphismData
  δ := SymBicatComp.compDelta H.χ K.χ H.δ K.δ
  δ_naturality := SymBicatComp.law_δ_naturality H.toMonoidalHomomorphismData
    K.toMonoidalHomomorphismData
  hta1 := MonoidalHomomorphismData.compMonoidal_hta1 H.toMonoidalHomomorphismData
    K.toMonoidalHomomorphismData H.hta1 K.hta1
  hta2 := MonoidalHomomorphismData.compMonoidal_hta2 H.toMonoidalHomomorphismData
    K.toMonoidalHomomorphismData H.hta2 K.hta2

end FurtherNotions
