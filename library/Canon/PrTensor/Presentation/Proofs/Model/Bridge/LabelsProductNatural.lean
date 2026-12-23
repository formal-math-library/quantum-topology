import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.PrTensor.Presentation.Proofs.TensPort.LabelTools
import Canon.PrTensor.Presentation.Proofs.TensPort.ArrowFamilies
import Canon.PrTensor.Presentation.Proofs.TensPort.TriangleComposite
import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Labels

/-!
# Naturality of the product on labels of bimodule categories and of functors

Pairs of products of bimodule categories over two given pairs of tensor categories, with pairs of
products of bimodule functors between them, relate the labels naturally in the spaces of all
1-morphisms; pairs of products of functors, with those of transformations, relate them in the
spaces of all 2-morphisms. These are the second and third clauses of
`PrTensor.TensPresentation.MatchesProduct`.

## Main results

* `BraidedDualizability.TensModel.TensCells.isSymmetricTensorFamily_one`
* `BraidedDualizability.TensModel.TensCells.isSymmetricTensorFamily_two`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open BrTensPresentation (arrowsOver)

namespace BraidedDualizability.TensModel.TensCells

open BrTensModel.Universe

variable {k : Type u} [Field k] {X : Canon.GammaSpace.{u + 1} 3} (A : TensCells k X)
  (products : A.ProductCells) (hS : IsSymmetricMonoidal (ofGammaSpace X))
  (hX : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ)))

include products hS hX

/-- Products of bimodule categories between fixed pairs of tensor categories, with products of
functors between them, give a symmetric family of monoidal products of 1-morphisms. -/
theorem isSymmetricTensorFamily_one {C₁ C₂ C D₁ D₂ D : TensCat k}
    (TC : TensCat.Product C₁ C₂ C) (TD : TensCat.Product D₁ D₂ D) :
    TensorCat.IsSymmetricTensorFamily (ofGammaSpace X ⋙ arrowsFunctor 2)
      (T := Σ p : BimodCatB C₁ D₁ × BimodCatB C₂ D₂ × BimodCatB C D,
        BimodCatB.ExternalProduct p.1 p.2.1 TC TD p.2.2)
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) // BimodCatB.IsProductFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) (A.one τ.1.1))
      (fun τ => objMap (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) (A.one τ.1.2.1))
      (fun τ => objMap (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) (A.one τ.1.2.2))
      (fun s => objMap (homSpaceMap (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _)
        (A.two s.1.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _)
        (A.two s.1.2.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _)
        (A.two s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  refine isSymmetricTensorFamily_of_isNaturalComposite hS.comp_arrowsFunctor
    (A := ofGammaSpace X ⋙ arrowsFunctor 2) <|
    isNaturalComposite_arrows_of_strict
    (S := fun τ τ' : (Σ p : BimodCatB C₁ D₁ × BimodCatB C₂ D₂ × BimodCatB C D,
        BimodCatB.ExternalProduct p.1 p.2.1 TC TD p.2.2) =>
      {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) × (τ.1.2.2 ⟶ τ'.1.2.2) //
        BimodCatB.IsProductFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2})
    hX ((ofGammaSpace X).map (HigherCat.SegalGamma.segalMorphism 2 0))
    ((ofGammaSpace X).map (HigherCat.SegalGamma.segalMorphism 2 1))
    ((ofGammaSpace X).map TensorCat.foldMorphism)
    (p := products.objProd TC) (q := products.objProd TD)
    (fun τ => products.bimoduleProd τ.2)
    (fun τ => A.bimodule τ.1.1) (fun τ => A.bimodule τ.1.2.1) (fun τ => A.bimodule τ.1.2.2)
    (fun τ => ?_)
    (fun s => A.functor s.1.1) (fun s => A.functor s.1.2.1) (fun s => A.functor s.1.2.2)
    fun s => ?_
  · rw [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
      ofGammaSpace_map_foldMorphism]
    exact products.faces_bimoduleProd τ.2
  · obtain ⟨e, he⟩ := s.2
    refine ⟨products.functorProd e he, ?_⟩
    rw [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
      ofGammaSpace_map_foldMorphism]
    exact products.faces_functorProd e he

/-- Products of bimodule functors between fixed products of bimodule categories, with products
of transformations between them, give a symmetric family of monoidal products of
2-morphisms. -/
theorem isSymmetricTensorFamily_two {C₁ C₂ C D₁ D₂ D : TensCat k} {M M' : BimodCatB C₁ D₁}
    {N N' : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D}
    {Q Q' : BimodCatB C D} (E : BimodCatB.ExternalProduct M N TC TD Q)
    (E' : BimodCatB.ExternalProduct M' N' TC TD Q') :
    TensorCat.IsSymmetricTensorFamily (ofGammaSpace X ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := Σ p : (M ⟶ M') × (N ⟶ N') × (Q ⟶ Q'),
        {e : BimodCatB.ProductComparison E E' p.1 p.2.1 p.2.2 //
          BimodCatB.IsProductVia E E' p.1 p.2.1 p.2.2 e})
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) //
          BimodCatB.IsProductTransformation E E' τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (arrowsOver (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _)
        (A.two τ.1.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _)
        (A.two τ.1.2.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _)
        (A.two τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver
        (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _) _ _) (A.three s.1.1))
      (fun s => objMap (homSpaceMap (arrowsOver
        (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _) _ _) (A.three s.1.2.1))
      (fun s => objMap (homSpaceMap (arrowsOver
        (homSpaceArrow ((ofGammaSpace X).obj (1 : ℕ)) _ _) _ _) _ _) (A.three s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  refine isSymmetricTensorFamily_of_isNaturalComposite
    hS.comp_arrowsFunctor.comp_arrowsFunctor
    (A := ofGammaSpace X ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) <|
    isNaturalComposite_doubleArrows_of_strict
    (S := fun τ τ' : (Σ p : (M ⟶ M') × (N ⟶ N') × (Q ⟶ Q'),
        {e : BimodCatB.ProductComparison E E' p.1 p.2.1 p.2.2 //
          BimodCatB.IsProductVia E E' p.1 p.2.1 p.2.2 e}) =>
      {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) × (τ.1.2.2 ⟶ τ'.1.2.2) //
        BimodCatB.IsProductTransformation E E' τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
    hX ((ofGammaSpace X).map (HigherCat.SegalGamma.segalMorphism 2 0))
    ((ofGammaSpace X).map (HigherCat.SegalGamma.segalMorphism 2 1))
    ((ofGammaSpace X).map TensorCat.foldMorphism)
    (m := products.bimoduleProd E) (m' := products.bimoduleProd E')
    (fun τ => products.functorProd τ.2.1 τ.2.2)
    (fun τ => A.functor τ.1.1) (fun τ => A.functor τ.1.2.1) (fun τ => A.functor τ.1.2.2)
    (fun τ => ?_)
    (fun s => A.transformation s.1.1) (fun s => A.transformation s.1.2.1)
    (fun s => A.transformation s.1.2.2) fun {τ τ'} s => ?_
  · rw [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
      ofGammaSpace_map_foldMorphism]
    exact products.faces_functorProd τ.2.1 τ.2.2
  · simp only [ofGammaSpace_map_segalMorphism_zero, ofGammaSpace_map_segalMorphism_one,
      ofGammaSpace_map_foldMorphism]
    obtain ⟨ω, h₁, h₂, h₃⟩ := products.exists_productTransformation τ.2.1 τ'.2.1 _ _ _ s.2
    exact ⟨ω, _, h₁, h₂, h₃, rfl⟩

end BraidedDualizability.TensModel.TensCells

end
