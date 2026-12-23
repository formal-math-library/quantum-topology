import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.Central

/-!
# A product of braided tensor categories as a central algebra

Every braided tensor category `W` embeds into its own Drinfeld centre by its braiding. So a
Deligne–Kelly product `W` of `A` and of the braiding reverse of `B` is an `A`–`B`-central algebra.

## Main definitions

* `Published2.ProductAlgebra.centralAlg`: the central algebra of a product.
-/

universe u

namespace Published2.ProductAlgebra

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {A B W : BrTensCat k}

/-- The **product `A ⊠ Bᵇᵒᵖ` as an `A`–`B`-central algebra**: the tensor category of a
Deligne–Kelly product `W` of the braided tensor categories `A` and `Bᵇᵒᵖ`, with the braided functor
`A ⊠ Bᵇᵒᵖ → Z(A ⊠ Bᵇᵒᵖ)` that equips each object with the half-braiding given by the braiding
of `W`.

See more: brochier-jordan-snyder-dualizability p.29
See more: brochier-jordan-snyder-dualizability p.34 -/
noncomputable def centralAlg (P : BrTensCat.Product A B.bop W) : CentralAlg A B where
  toTensCat := W.toTensCat
  functor := P.functor ⋙ Center.ofBraided W.carrier
  monoidal := (inferInstance : (P.functor ⋙ Center.ofBraided W.carrier).Monoidal)
  isProdBraided :=
    letI := PrTensorLemmas.ofBraidedBraided W.carrier
    TensorCat.comp_braided_braiding P.functor (Center.ofBraided W.carrier) P.isProdBraided
  isCocontinuousBilinear := P.isDeligneKellyProduct.isCocontinuousBilinear

end Published2.ProductAlgebra
