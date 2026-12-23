/-
The bimodule of an amplified endomorphism of an algebra.
-/
import Canon.Lemmas.Links2.Sector.Columns
import Canon.Published2.Sector.Monoidal
import Canon.Subfactor.BimodCat

/-!
# The bimodule of an amplified endomorphism

An amplified endomorphism `ρ` of an algebra `A` gives a bimodule over `A`: the columns `x` over `A`
with `ρ(1) x = x`, on which `a` acts on the left by the matrix `ρ(a)`, and on the right by
multiplication of the entries. An intertwiner from `ρ` to `σ`, which is a matrix, gives a map of
bimodules.

## Main definitions

* `Published2.AmplifiedEnd.bimodule ρ`: the bimodule of `ρ`.
* `Published2.AmplifiedEnd.bimoduleFunctor k A`: the functor from the amplified endomorphisms of `A`
  to the bimodules over `A`.
-/

open CategoryTheory TensorProduct

universe w u

namespace Published2.AmplifiedEnd

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The **bimodule of an amplified endomorphism** `ρ` of `A`: the columns `x` over `A`, with one
entry for each index of `ρ`, that satisfy `ρ(1) x = x`. The element `a ⊗ b` of `A ⊗ Aᵐᵒᵖ` sends `x`
to `ρ(a) x b`.

See more: standard textbooks -/
def bimodule (ρ : AmplifiedEnd k A) : Subfactor.BimodCatB k A :=
  ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) ρ.columns

variable (k A) in
/-- The **functor from amplified endomorphisms to bimodules** over `A`: it sends `ρ` to the bimodule
of `ρ`, and an intertwiner `t` from `ρ` to `σ` to the map `x ↦ t x` of columns.

See more: standard textbooks -/
def bimoduleFunctor : AmplifiedEnd k A ⥤ Subfactor.BimodCatB k A where
  obj := bimodule
  map t := ModuleCat.ofHom (mulColumns t)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext x.2)
  map_comp s t := ModuleCat.hom_ext
    (LinearMap.ext fun x => Subtype.ext (Matrix.mulVec_mulVec x.1 t.1 s.1).symm)

end Published2.AmplifiedEnd
