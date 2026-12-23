import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Cells
import Canon.PrTensor.Presentation.Proofs.Model.Relations

/-!
# Products of cells in the terms of the model

Presentations of products of bimodule categories, of bimodule functors and of transformations
give the corresponding products of the model.

## Main definitions

* `BraidedDualizability.TensModel.toBimoduleProduct`,
  `BraidedDualizability.TensModel.toFunctorProduct`: products of 1- and 2-morphisms.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear
open scoped CategoryTheory.Prod
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.TensModel

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k]

section External

variable {A₁ A₂ A B₁ B₂ B : PrTensor.TensCat k}
  {M M' : PrTensor.BimodCatB A₁ B₁} {N N' : PrTensor.BimodCatB A₂ B₂}
  {TA : PrTensor.TensCat.Product A₁ A₂ A} {TB : PrTensor.TensCat.Product B₁ B₂ B}
  {P P' : PrTensor.BimodCatB A B} (E : PrTensor.BimodCatB.ExternalProduct M N TA TB P)

open PrTensor.BimodCatB (ProductComparison IsProductVia IsProductTransformation)

/-- A presentation of a bimodule category as a Deligne–Kelly product, in the terms of the model. -/
def toBimoduleProduct : BimoduleProduct (tensProduct TA) (tensProduct TB) (bimod M) (bimod N)
    (bimod P) where
  box := Functor.uncurry.obj E.functor
  isDeligneKellyProduct :=
    (isDeligneKellyProduct_iff.1 E.isDeligneKellyProduct).of_iso
      (Functor.currying.unitIso.app E.functor)
  leftIso c m := (E.leftIso c.1 c.2 m.1 m.2).symm
  leftIso_naturality {c c'} f {m m'} g := by
    change (TA.functor.map f ⊙ₗₘ ((E.functor.map g.1).app m.2 ≫ (E.functor.obj m'.1).map g.2)) ≫
        (E.leftIso c'.1 c'.2 m'.1 m'.2).inv =
      (E.leftIso c.1 c.2 m.1 m.2).inv ≫ (E.functor.map (f.1 ⊙ₗₘ g.1)).app (c.2 ⊙ₗ m.2) ≫
        (E.functor.obj (c'.1 ⊙ₗ m'.1)).map (f.2 ⊙ₗₘ g.2)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Category.assoc]
    exact (E.leftIso_naturality f.1 f.2 g.1 g.2).symm
  leftIso_assoc c c' m := by
    change μ TA.functor c c' ⊵ₗ (E.functor.obj m.1).obj m.2 ≫
        (E.leftIso (c.1 ⊗ c'.1) (c.2 ⊗ c'.2) m.1 m.2).inv ≫
          (E.functor.map (αₗ c.1 c'.1 m.1).hom).app ((c.2 ⊗ c'.2) ⊙ₗ m.2) ≫
            (E.functor.obj (c.1 ⊙ₗ c'.1 ⊙ₗ m.1)).map (αₗ c.2 c'.2 m.2).hom =
      (αₗ (TA.functor.obj c) (TA.functor.obj c') ((E.functor.obj m.1).obj m.2)).hom ≫
        TA.functor.obj c ⊴ₗ (E.leftIso c'.1 c'.2 m.1 m.2).inv ≫
          (E.leftIso c.1 c.2 (c'.1 ⊙ₗ m.1) (c'.2 ⊙ₗ m.2)).inv
    rw [← cancel_mono (E.leftIso c.1 c.2 (c'.1 ⊙ₗ m.1) (c'.2 ⊙ₗ m.2)).hom,
      ← cancel_mono (TA.functor.obj c ⊴ₗ (E.leftIso c'.1 c'.2 m.1 m.2).hom)]
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    rw [E.leftIso_associativity c.1 c'.1 c.2 c'.2 m.1 m.2, Iso.inv_hom_id_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp
  leftIso_unit m := by
    change ε TA.functor ⊵ₗ (E.functor.obj m.1).obj m.2 ≫
        (E.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m.1 m.2).inv ≫
          (E.functor.map (λₗ m.1).hom).app (𝟙_ A₂.carrier ⊙ₗ m.2) ≫
            (E.functor.obj m.1).map (λₗ m.2).hom = (λₗ ((E.functor.obj m.1).obj m.2)).hom
    rw [← E.leftIso_unitality, Iso.inv_hom_id_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp
  rightIso m d := (E.rightIso m.1 m.2 d.1 d.2).symm
  rightIso_naturality {m m'} g {d d'} f := by
    change (((E.functor.map g.1).app m.2 ≫ (E.functor.obj m'.1).map g.2) ⊙ᵣₘ TB.functor.map f) ≫
        (E.rightIso m'.1 m'.2 d'.1 d'.2).inv =
      (E.rightIso m.1 m.2 d.1 d.2).inv ≫ (E.functor.map (g.1 ⊙ᵣₘ f.1)).app (m.2 ⊙ᵣ d.2) ≫
        (E.functor.obj (m'.1 ⊙ᵣ d'.1)).map (g.2 ⊙ᵣₘ f.2)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Category.assoc]
    exact (E.rightIso_naturality g.1 g.2 f.1 f.2).symm
  rightIso_assoc m d d' := by
    change (E.functor.obj m.1).obj m.2 ⊴ᵣ μ TB.functor d d' ≫
        (E.rightIso m.1 m.2 (d.1 ⊗ d'.1) (d.2 ⊗ d'.2)).inv ≫
          (E.functor.map (αᵣ m.1 d.1 d'.1).hom).app (m.2 ⊙ᵣ (d.2 ⊗ d'.2)) ≫
            (E.functor.obj ((m.1 ⊙ᵣ d.1) ⊙ᵣ d'.1)).map (αᵣ m.2 d.2 d'.2).hom =
      (αᵣ ((E.functor.obj m.1).obj m.2) (TB.functor.obj d) (TB.functor.obj d')).hom ≫
        (E.rightIso m.1 m.2 d.1 d.2).inv ⊵ᵣ TB.functor.obj d' ≫
          (E.rightIso (m.1 ⊙ᵣ d.1) (m.2 ⊙ᵣ d.2) d'.1 d'.2).inv
    rw [← cancel_mono (E.rightIso (m.1 ⊙ᵣ d.1) (m.2 ⊙ᵣ d.2) d'.1 d'.2).hom,
      ← cancel_mono ((E.rightIso m.1 m.2 d.1 d.2).hom ⊵ᵣ TB.functor.obj d')]
    simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    rw [E.rightIso_associativity m.1 m.2 d.1 d'.1 d.2 d'.2, Iso.inv_hom_id_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp
  rightIso_unit m := by
    change (E.functor.obj m.1).obj m.2 ⊴ᵣ ε TB.functor ≫
        (E.rightIso m.1 m.2 (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).inv ≫
          (E.functor.map (ρᵣ m.1).hom).app (m.2 ⊙ᵣ 𝟙_ B₂.carrier) ≫
            (E.functor.obj m.1).map (ρᵣ m.2).hom = (ρᵣ ((E.functor.obj m.1).obj m.2)).hom
    rw [← E.rightIso_unitality, Iso.inv_hom_id_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp
  middle c m d := by
    change (E.leftIso c.1 c.2 m.1 m.2).inv ⊵ᵣ TB.functor.obj d ≫
        (E.rightIso (c.1 ⊙ₗ m.1) (c.2 ⊙ₗ m.2) d.1 d.2).inv ≫
          (E.functor.map (TensorCat.BimoduleCategory.middleAssocIso c.1 m.1 d.1).hom).app
              ((c.2 ⊙ₗ m.2) ⊙ᵣ d.2) ≫
            (E.functor.obj (c.1 ⊙ₗ m.1 ⊙ᵣ d.1)).map
              (TensorCat.BimoduleCategory.middleAssocIso c.2 m.2 d.2).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (TA.functor.obj c) ((E.functor.obj m.1).obj m.2)
          (TB.functor.obj d)).hom ≫
        TA.functor.obj c ⊴ₗ (E.rightIso m.1 m.2 d.1 d.2).inv ≫
          (E.leftIso c.1 c.2 (m.1 ⊙ᵣ d.1) (m.2 ⊙ᵣ d.2)).inv
    rw [← cancel_mono (E.leftIso c.1 c.2 (m.1 ⊙ᵣ d.1) (m.2 ⊙ᵣ d.2)).hom,
      ← cancel_mono (TA.functor.obj c ⊴ₗ (E.rightIso m.1 m.2 d.1 d.2).hom)]
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    rw [E.middle c.1 c.2 m.1 m.2 d.1 d.2, Iso.inv_hom_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc]
    simp



variable {E : PrTensor.BimodCatB.ExternalProduct M N TA TB P}
  {E' : PrTensor.BimodCatB.ExternalProduct M' N' TA TB P'}
  {F F₂ : M ⟶ M'} {G G₂ : N ⟶ N'} {H H₂ : P ⟶ P'}


/-- Isomorphisms that present a bimodule functor as a product of two, in the terms of the model. -/
def toFunctorProduct {e : ProductComparison E E' F G H} (he : IsProductVia E E' F G H e) :
    FunctorProduct (toBimoduleProduct E) (toBimoduleProduct E') (toBimHom F).obj (toBimHom G).obj
      (toBimHom H).obj where
  iso := NatIso.ofComponents (fun m => e m.1 m.2) fun {m m'} f => he.1 f.1 f.2
  leftAction c m := by
    change μₗ H.toBimoduleFunctor.toFunctor (TA.functor.obj c) ((E.functor.obj m.1).obj m.2) ≫
        H.toBimoduleFunctor.toFunctor.map (E.leftIso c.1 c.2 m.1 m.2).inv ≫
          (e (c.1 ⊙ₗ m.1) (c.2 ⊙ₗ m.2)).hom =
      TA.functor.obj c ⊴ₗ (e m.1 m.2).hom ≫
        (E'.leftIso c.1 c.2 (F.toBimoduleFunctor.toFunctor.obj m.1)
          (G.toBimoduleFunctor.toFunctor.obj m.2)).inv ≫
          (E'.functor.map (μₗ F.toBimoduleFunctor.toFunctor c.1 m.1)).app
            (c.2 ⊙ₗ G.toBimoduleFunctor.toFunctor.obj m.2) ≫
            (E'.functor.obj (F.toBimoduleFunctor.toFunctor.obj (c.1 ⊙ₗ m.1))).map
              (μₗ G.toBimoduleFunctor.toFunctor c.2 m.2)
    have h := he.2.1 c.1 c.2 m.1 m.2
    rw [← cancel_mono ((E'.functor.map (δₗ F.toBimoduleFunctor.toFunctor c.1 m.1)).app
        (G.toBimoduleFunctor.toFunctor.obj (c.2 ⊙ₗ m.2)) ≫
      (E'.functor.obj (c.1 ⊙ₗ F.toBimoduleFunctor.toFunctor.obj m.1)).map
        (δₗ G.toBimoduleFunctor.toFunctor c.2 m.2) ≫
        (E'.leftIso c.1 c.2 (F.toBimoduleFunctor.toFunctor.obj m.1)
          (G.toBimoduleFunctor.toFunctor.obj m.2)).hom)]
    simp only [Category.assoc]
    rw [← h, ← H.toBimoduleFunctor.toFunctor.map_comp_assoc, Iso.inv_hom_id,
      H.toBimoduleFunctor.toFunctor.map_id, Category.id_comp,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc]
    simp only [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  rightAction m d := by
    change μᵣ H.toBimoduleFunctor.toFunctor ((E.functor.obj m.1).obj m.2) (TB.functor.obj d) ≫
        H.toBimoduleFunctor.toFunctor.map (E.rightIso m.1 m.2 d.1 d.2).inv ≫
          (e (m.1 ⊙ᵣ d.1) (m.2 ⊙ᵣ d.2)).hom =
      (e m.1 m.2).hom ⊵ᵣ TB.functor.obj d ≫
        (E'.rightIso (F.toBimoduleFunctor.toFunctor.obj m.1)
          (G.toBimoduleFunctor.toFunctor.obj m.2) d.1 d.2).inv ≫
          (E'.functor.map (μᵣ F.toBimoduleFunctor.toFunctor m.1 d.1)).app
            (G.toBimoduleFunctor.toFunctor.obj m.2 ⊙ᵣ d.2) ≫
            (E'.functor.obj (F.toBimoduleFunctor.toFunctor.obj (m.1 ⊙ᵣ d.1))).map
              (μᵣ G.toBimoduleFunctor.toFunctor m.2 d.2)
    have h := he.2.2 m.1 m.2 d.1 d.2
    rw [← cancel_mono ((E'.functor.map (δᵣ F.toBimoduleFunctor.toFunctor m.1 d.1)).app
        (G.toBimoduleFunctor.toFunctor.obj (m.2 ⊙ᵣ d.2)) ≫
      (E'.functor.obj (F.toBimoduleFunctor.toFunctor.obj m.1 ⊙ᵣ d.1)).map
        (δᵣ G.toBimoduleFunctor.toFunctor m.2 d.2) ≫
        (E'.rightIso (F.toBimoduleFunctor.toFunctor.obj m.1)
          (G.toBimoduleFunctor.toFunctor.obj m.2) d.1 d.2).hom)]
    simp only [Category.assoc]
    rw [← h, ← H.toBimoduleFunctor.toFunctor.map_comp_assoc, Iso.inv_hom_id,
      H.toBimoduleFunctor.toFunctor.map_id, Category.id_comp,
      Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
    simp only [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ]
    simp

/-- A product of two transformations is one in the terms of the model. -/
theorem isExternalTransformation_of_isProductTransformation {e : ProductComparison E E' F G H}
    {e₂ : ProductComparison E E' F₂ G₂ H₂} {α : F ⟶ F₂} {β : G ⟶ G₂} {γ : H ⟶ H₂}
    (h : IsProductTransformation E E' e e₂ α β γ) :
    (toFunctorProduct h.1).IsExternalTransformation (toFunctorProduct h.2.1)
      (toBimHomTransformation α).hom (toBimHomTransformation β).hom
      (toBimHomTransformation γ).hom :=
  fun m => h.2.2 m.1 m.2

end External

end BraidedDualizability.TensModel

end
