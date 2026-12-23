import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.ProductUnique

/-!
# The braided functor between two products given by a pair of braided functors

Two braided cocontinuous linear functors between the factors of two products of braided tensor
categories induce a braided one between the products, which commutes with the two inclusions.

## Main results

* `BraidedDualizability.BrTensModel.Duals.exists_productMap`: the functor between the products.
* `BraidedDualizability.BrTensModel.Duals.brFunctor`: a functor between translated categories.
-/

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.BrTensModel.Duals

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {X Y P X₁ Y₁ P₁ : BrTensCat k}

open Canon.Bridge.PrTensorCells in
/-- A functor of braided tensor categories between the translated ones. -/
abbrev brFunctor {X Y : BrTensCat k} (G : X.carrier ⥤ Y.carrier) :
    (br X).carrier ⥤ (br Y).carrier :=
  G

open Canon.Bridge.PrTensorCells in
attribute [local instance] brBraided in
/-- A braided functor is braided between the translated categories. -/
noncomputable instance brFunctorBraided {X Y : BrTensCat k} (G : X.carrier ⥤ Y.carrier)
    [G.Braided] : (brFunctor G).Braided :=
  ‹G.Braided›

/-- Two braided functors on the factors induce a braided functor between the products. -/
theorem exists_productMap (π : BrTensCat.Product X Y P) (π₁ : BrTensCat.Product X₁ Y₁ P₁)
    (F : X.carrier ⥤ X₁.carrier) [F.Braided] (hF : IsCocontinuousLinear k F)
    (G : Y.carrier ⥤ Y₁.carrier) [G.Braided] (hG : IsCocontinuousLinear k G) :
    ∃ (H : P.carrier ⥤ P₁.carrier) (_ : H.Braided)
      (i : π.functor ⋙ H ≅ F.prod G ⋙ π₁.functor),
      IsCocontinuousLinear k H ∧ NatTrans.IsMonoidal i.hom := by
  have := P₁.isPrTensor.locallyPresentable
  have hT : PrTensor.IsCocontinuousBilinear k (Functor.curry.obj (F.prod G ⋙ π₁.functor)) :=
    IsCocontinuousBilinear.of_iso
      (T := F ⋙ Functor.curry.obj π₁.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G)
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _)))
      (π₁.isDeligneKellyProduct.isCocontinuousBilinear.precomp hF hG)
  obtain ⟨H, hH, ⟨i⟩⟩ := (isDeligneKellyProduct_iff.1 π.isDeligneKellyProduct).exists_functor_pairs
    (F.prod G ⋙ π₁.functor) (isCocontinuousBilinear_iff.1 hT)
  obtain ⟨b, hm⟩ := PrTensorLemmas.exists_braided_isMonoidal k π.functor
    (F.prod G ⋙ π₁.functor) π.isDeligneKellyProduct P.isPrTensor P₁.isPrTensor
    (isCocontinuousLinear_iff.2 hH) i π.isProdBraided
    (isProdBraided_prod_comp π₁.isProdBraided F G)
  exact ⟨H, b, i, isCocontinuousLinear_iff.2 hH, hm⟩

variable {π : BrTensCat.Product X Y P} {π₁ : BrTensCat.Product X₁ Y₁ P₁}
  {F : X.carrier ⥤ X₁.carrier} [F.Monoidal] {G : Y.carrier ⥤ Y₁.carrier} [G.Monoidal]
  {H : P.carrier ⥤ P₁.carrier} [H.Monoidal] (i : π.functor ⋙ H ≅ F.prod G ⋙ π₁.functor)

/-- A functor between products that is a pair on pure tensors, on the first factor. -/
noncomputable def inFstSquare : (Prod.sectL X.carrier (𝟙_ Y.carrier) ⋙ π.functor) ⋙ H ≅
      F ⋙ Prod.sectL X₁.carrier (𝟙_ Y₁.carrier) ⋙ π₁.functor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sectLProdIso F G) π₁.functor ≪≫ Functor.associator _ _ _

/-- A functor between products that is a pair on pure tensors, on the second factor. -/
noncomputable def inSndSquare : (Prod.sectR (𝟙_ X.carrier) Y.carrier ⋙ π.functor) ⋙ H ≅
      G ⋙ Prod.sectR (𝟙_ X₁.carrier) Y₁.carrier ⋙ π₁.functor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sectRProdIso F G) π₁.functor ≪≫ Functor.associator _ _ _

variable [NatTrans.IsMonoidal i.hom]

/-- The square on the first factor is monoidal. -/
instance isMonoidal_inFstSquare : NatTrans.IsMonoidal (inFstSquare i).hom := by
  dsimp [inFstSquare]
  infer_instance

/-- The square on the second factor is monoidal. -/
instance isMonoidal_inSndSquare : NatTrans.IsMonoidal (inSndSquare i).hom := by
  dsimp [inSndSquare]
  infer_instance

end BraidedDualizability.BrTensModel.Duals
