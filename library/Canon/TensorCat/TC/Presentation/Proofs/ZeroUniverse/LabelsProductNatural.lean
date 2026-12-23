/-
Naturality of the monoidal product of a model of the Morita 3-category.
-/
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.CellArrowFamilies
import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.BimoduleProduct
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.Labels
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.Symmetry
import Canon.Other.Proofs.HigherCategory.TensorMorita.Model

/-!
# The monoidal product of a model is natural

In a model of the Morita 3-category one family of strict cells over two points serves all Deligne
products of bimodule functors between given products of bimodule categories, and one family all
Deligne products of bimodule transformations between given products of bimodule functors.

* `isSymmetricTensorFamily_product_two`,
  `isSymmetricTensorFamily_product_three`: the fields `product_two` and
  `product_three` of `TensorCat.TCPresentation` for the labels of a model.
-/


noncomputable section

open CategoryTheory Simplicial Opposite
open TensorCat (FinTensorCat FinBimodCat foldMorphism)

namespace FusionFieldTheory.ZeroUniverse

open Canon Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow doubleArrowMap)
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

variable {k : Type} [Field k] (T : TensorMoritaModel k)

/-- The products of the labels of bimodule functors between products of given bimodule
categories are natural. -/
theorem isSymmetricTensorFamily_product_two {C₁ C₂ C D₁ D₂ D : FinTensorCat.{0, 0, 1} k}
    (TC : FinTensorCat.Product C₁ C₂ C) (TD : FinTensorCat.Product D₁ D₂ D) :
    TensorCat.IsSymmetricTensorFamily (ofGammaSpace T.category.space ⋙ arrowsFunctor 2)
      (T := Σ (M : FinBimodCat k C₁ D₁) (N : FinBimodCat k C₂ D₂) (Q : FinBimodCat k C D),
        FinBimodCat.ExternalProduct M N TC TD Q)
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        ∃ i, TensorCat.SubThreeCat.IsProductTransformation τ.2.2.2 τ'.2.2.2 i i
          (𝟙 s.1) (𝟙 s.2.1) (𝟙 s.2.2)})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (homSpaceArrow ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (T.cells.obj C₁.toOther) (T.cells.obj D₁.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule τ.1.toOther)))
      (fun τ => objMap (homSpaceArrow ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (T.cells.obj C₂.toOther) (T.cells.obj D₂.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule τ.2.1.toOther)))
      (fun τ => objMap (homSpaceArrow ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule τ.2.2.1.toOther)))
      (fun {τ τ'} s => objMap (homSpaceMap
          (homSpaceArrow ((ofGammaSpace T.category.space).obj (1 : ℕ))
            (T.cells.obj C₁.toOther) (T.cells.obj D₁.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule τ.1.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule τ'.1.toOther)))
        (objMap (homTo₂ ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _)
          (T.cells.functor (toOtherFunctor s.1.1))))
      (fun {τ τ'} s => objMap (homSpaceMap
          (homSpaceArrow ((ofGammaSpace T.category.space).obj (1 : ℕ))
            (T.cells.obj C₂.toOther) (T.cells.obj D₂.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule τ.2.1.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule τ'.2.1.toOther)))
        (objMap (homTo₂ ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _)
          (T.cells.functor (toOtherFunctor s.1.2.1))))
      (fun {τ τ'} s => objMap (homSpaceMap
          (homSpaceArrow ((ofGammaSpace T.category.space).obj (1 : ℕ))
            (T.cells.obj C.toOther) (T.cells.obj D.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule τ.2.2.1.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule τ'.2.2.1.toOther)))
        (objMap (homTo₂ ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _)
          (T.cells.functor (toOtherFunctor s.1.2.2))))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  obtain ⟨-, objProd, hobj, bimoduleProd, hbim, functorProd, hfun, -⟩ := T.monoidalProduct
  exact isSymmetricTensorFamily_of_isNaturalComposite
    (isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal).1.comp_arrowsFunctor
    (A := ofGammaSpace T.category.space ⋙ arrowsFunctor 2) <|
    isNaturalComposite_arrows_of_strict
    (S := fun τ τ' : (Σ (M : FinBimodCat k C₁ D₁) (N : FinBimodCat k C₂ D₂)
        (Q : FinBimodCat k C D), FinBimodCat.ExternalProduct M N TC TD Q) =>
      {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        ∃ i, TensorCat.SubThreeCat.IsProductTransformation τ.2.2.2 τ'.2.2.2 i i
          (𝟙 s.1) (𝟙 s.2.1) (𝟙 s.2.2)})
    (isCompleteNFoldSegal_one T)
    ((ofGammaSpace T.category.space).map (SegalGamma.segalMorphism 2 0))
    ((ofGammaSpace T.category.space).map (SegalGamma.segalMorphism 2 1))
    ((ofGammaSpace T.category.space).map foldMorphism)
    (p := objProd (productToOther TC)) (q := objProd (productToOther TD))
        (fun τ => bimoduleProd (externalProductToOther τ.2.2.2))
    (fun τ => T.cells.bimodule τ.1.toOther) (fun τ => T.cells.bimodule τ.2.1.toOther)
    (fun τ => T.cells.bimodule τ.2.2.1.toOther)
    (fun τ => by
      rw [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
        ofGammaSpace_map_foldMorphism]
      exact hbim (externalProductToOther τ.2.2.2))
    (fun s => T.cells.functor (toOtherFunctor s.1.1))
    (fun s => T.cells.functor (toOtherFunctor s.1.2.1))
    (fun s => T.cells.functor (toOtherFunctor s.1.2.2))
    fun s => by
      obtain ⟨e, he, -, -⟩ := s.2
      refine ⟨functorProd (isProductViaToOther he), ?_⟩
      rw [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
        ofGammaSpace_map_foldMorphism]
      exact hfun (isProductViaToOther he)

/-- The products of the labels of bimodule transformations between products of given bimodule
functors are natural. -/
theorem isSymmetricTensorFamily_product_three {C₁ C₂ C D₁ D₂ D : FinTensorCat.{0, 0, 1} k}
    {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {TC : FinTensorCat.Product C₁ C₂ C} {TD : FinTensorCat.Product D₁ D₂ D}
    {Q Q' : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M N TC TD Q)
    (E' : FinBimodCat.ExternalProduct M' N' TC TD Q') :
    TensorCat.IsSymmetricTensorFamily
      (ofGammaSpace T.category.space ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := Σ (f : M ⟶ M') (g : N ⟶ N') (h : Q ⟶ Q'),
        {i : TensorCat.SubThreeCat.ProductComparison E E' f g h //
          TensorCat.SubThreeCat.IsProductTransformation E E' i i (𝟙 f) (𝟙 g) (𝟙 h)})
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        TensorCat.SubThreeCat.IsProductTransformation E E' τ.2.2.2.1 τ'.2.2.2.1
          s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (doubleArrowMap ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule M'.toOther)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ.1))))
      (fun τ => objMap (doubleArrowMap ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule N'.toOther)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ.2.1))))
      (fun τ => objMap (doubleArrowMap ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther))
          (objMap (homTo _ _ _) (T.cells.bimodule Q'.toOther)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ.2.2.1))))
      (fun {τ τ'} s => objMap (homSpaceMap
          (doubleArrowMap ((ofGammaSpace T.category.space).obj (1 : ℕ))
            (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
            (objMap (homTo _ _ _) (T.cells.bimodule M'.toOther)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ.1)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ'.1))))
        (objMap (homTo₃ ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _)
          (T.cells.transformation (toOtherTransformation s.1.1))))
      (fun {τ τ'} s => objMap (homSpaceMap
          (doubleArrowMap ((ofGammaSpace T.category.space).obj (1 : ℕ))
            (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
            (objMap (homTo _ _ _) (T.cells.bimodule N'.toOther)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ.2.1)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ'.2.1))))
        (objMap (homTo₃ ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _)
          (T.cells.transformation (toOtherTransformation s.1.2.1))))
      (fun {τ τ'} s => objMap (homSpaceMap
          (doubleArrowMap ((ofGammaSpace T.category.space).obj (1 : ℕ))
            (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther))
            (objMap (homTo _ _ _) (T.cells.bimodule Q'.toOther)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ.2.2.1)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor τ'.2.2.1))))
        (objMap (homTo₃ ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _)
          (T.cells.transformation (toOtherTransformation s.1.2.2))))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  obtain ⟨-, objProd, hobj, bimoduleProd, hbim, functorProd, hfun, htrans⟩ := T.monoidalProduct
  exact isSymmetricTensorFamily_of_isNaturalComposite
    (isSymmetricMonoidalComplete_ofGammaSpace
      T.category.symmetricMonoidal).1.comp_arrowsFunctor.comp_arrowsFunctor
    (A := ofGammaSpace T.category.space ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) <|
    isNaturalComposite_doubleArrows_of_strict
    (S := fun τ τ' : (Σ (f : M ⟶ M') (g : N ⟶ N') (h : Q ⟶ Q'),
        {i : TensorCat.SubThreeCat.ProductComparison E E' f g h //
          TensorCat.SubThreeCat.IsProductTransformation E E' i i (𝟙 f) (𝟙 g) (𝟙 h)}) =>
      {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        TensorCat.SubThreeCat.IsProductTransformation E E' τ.2.2.2.1 τ'.2.2.2.1 s.1 s.2.1 s.2.2})
    (isCompleteNFoldSegal_one T)
    ((ofGammaSpace T.category.space).map (SegalGamma.segalMorphism 2 0))
    ((ofGammaSpace T.category.space).map (SegalGamma.segalMorphism 2 1))
    ((ofGammaSpace T.category.space).map foldMorphism)
    (m := bimoduleProd (externalProductToOther E)) (m' := bimoduleProd (externalProductToOther E'))
    (fun τ => functorProd (isProductViaToOther τ.2.2.2.2.1))
    (fun τ => T.cells.functor (toOtherFunctor τ.1))
    (fun τ => T.cells.functor (toOtherFunctor τ.2.1))
    (fun τ => T.cells.functor (toOtherFunctor τ.2.2.1))
    (fun τ => by
      rw [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
        ofGammaSpace_map_foldMorphism]
      exact hfun (isProductViaToOther τ.2.2.2.2.1))
    (fun s => T.cells.transformation (toOtherTransformation s.1.1))
    (fun s => T.cells.transformation (toOtherTransformation s.1.2.1))
    (fun s => T.cells.transformation (toOtherTransformation s.1.2.2))
    fun {τ τ'} s => by
      simp only [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
        ofGammaSpace_map_foldMorphism]
      exact htrans (isProductViaToOther τ.2.2.2.2.1) (isProductViaToOther τ'.2.2.2.2.1)
          _ _ _ (isProductTransformation_toOther s.2)

end FusionFieldTheory.ZeroUniverse

end
