import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.PrTensor.VectProduct
import Canon.PrTensor.RightRegular
import Canon.Published2.ProductAlgebra

/-!
# Tests for a product of braided tensor categories as a central algebra

* The half-braiding of an object `a ⊠ b` is the braiding of the product.
* A product of the vector spaces with `Bᵇᵒᵖ` gives the regular algebra of the braiding reverse of
  `B`, as an algebra over the vector spaces and `B`.
-/

namespace Published2.ProductAlgebra.Sanity

open CategoryTheory MonoidalCategory PrTensor

/-- **The half-braiding** of `a ⊠ b` is the braiding of the product. -/
theorem centralAlg_β {k : Type} [Field k] {A B W : BrTensCat k} (P : BrTensCat.Product A B.bop W)
    (a : A.carrier) (b : B.carrier) (w : W.carrier) :
    (((centralAlg P).functor.obj (a, b)).2.β w).hom = (β_ (P.functor.obj (a, b)) w).hom :=
  rfl

/-- **The first factor is trivial**: a product of the vector spaces with `Bᵇᵒᵖ` is right regular,
that is, equivalent to `B` as a module category over `B`. -/
theorem exists_isRightRegular {k : Type} [Field k] (B : BrTensCat k) :
    ∃ P : BrTensCat.Product (BrTensCat.vect k) B.bop B.bop, (centralAlg P).IsRightRegular := by
  obtain ⟨T, hT, hb, hc, ⟨e⟩⟩ := PrTensorLemmas.exists_unitTensor k B.bop.carrier B.bop.isPrTensor
  have := B.bop.isPrTensor.locallyPresentable
  refine ⟨{ functor := T
            monoidal := hT
            isProdBraided := hb
            isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_of_unit k _ hc e }, ?_⟩
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ e.symm Functor.isEquivalence_refl

end Published2.ProductAlgebra.Sanity
