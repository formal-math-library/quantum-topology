import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Composite
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Exchange
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Products
import Canon.PrTensor.Presentation.Proofs.Model.CellComposition
import Canon.PrTensor.Presentation.Proofs.Model.CellEquivalence
import Canon.PrTensor.Presentation.Proofs.Model.CellFunctorFull
import Canon.PrTensor.Presentation.Proofs.Model.CellObject
import Canon.PrTensor.Presentation.Proofs.Model.CellProductHom
import Canon.PrTensor.Presentation.Proofs.Model.CellTriangle

/-!
# Cells of presentable tensor categories in strings of Morita diagrams

The diagram of strings of Morita diagrams carries cell data of presentable tensor categories,
bimodule categories, cocontinuous bimodule functors, their composites and their Deligne–Kelly
products, stated in the cells of `PrTensor`.

## Main definitions

* `BraidedDualizability.TensModel.toBimHomFunctor`: morphisms of bimodule categories as
  cocontinuous bimodule functors, functorially.
* `BraidedDualizability.TensModel.moritaCellData`: the cell data.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Canon.Bridge.PrTensorCells

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon BrTensModel.Universe.TensorMoritaDiagram PrTensor

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k]

/-- Morphisms of bimodule categories as cocontinuous bimodule functors, functorially. -/
def toBimHomFunctor {C D : TensCat k} (M N : BimodCatB C D) : (M ⟶ N) ⥤
    BimHom k (tens C).carrier (tens D).carrier (bimod M).carrier (bimod N).carrier where
  obj := toBimHom
  map := toBimHomTransformation
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k) in
/-- The cell data of presentable tensor categories in the strings of Morita diagrams. -/
def moritaCellData : CellData k (moritaStrings k) where
  obj C := TensorCat.moritaObj (tens C)
  bimodule M := TensorCatBimodule.moritaEdge (bimod M)
  bimodule_source M := TensorCatBimodule.moritaEdge_source (bimod M)
  bimodule_target M := TensorCatBimodule.moritaEdge_target (bimod M)
  functor M N := toBimHomFunctor M N ⋙ TensorCatBimodule.moritaFunctor (bimod M) (bimod N)
  functor_source F := TensorCatBimodule.moritaFunctor_source _ _ (toBimHom F)
  functor_target F := TensorCatBimodule.moritaFunctor_target _ _ (toBimHom F)
  functor_left F := TensorCatBimodule.moritaFunctor_left _ _ (toBimHom F)
  functor_right F := TensorCatBimodule.moritaFunctor_right _ _ (toBimHom F)
  functor_fixesEnds η :=
    TensorCatBimodule.moritaFunctor_fixesEnds _ _ (toBimHomTransformation η)
  exists_obj x := by
    obtain ⟨S, hS⟩ := moritaStrings.exists_obj x
    exact ⟨tensBack S, hS⟩
  exists_bimodule x h₁ h₀ := by
    obtain ⟨M, hM⟩ := moritaStrings.exists_bimodule x h₁ h₀
    exact ⟨bimodBack M, hM⟩
  exists_functor x h₁ h₀ hl hr := by
    obtain ⟨F, hF⟩ := TensorCatBimodule.exists_moritaFunctor_iso x h₁ h₀ hl hr
    exact ⟨ofBimHom F, hF⟩
  map_bijective F G :=
    (TensorCatBimodule.moritaFunctor_map_bijective (toBimHom F) (toBimHom G)).comp
      toBimHomTransformation.bijective
  comp {_ _ M N R} F G :=
    TensorCatBimodule.moritaComp (bimod M) (bimod N) (bimod R) (toBimHom F) (toBimHom G)
  comp_faces {_ _ M N R} F G :=
    TensorCatBimodule.moritaComp_faces (bimod M) (bimod N) (bimod R) (toBimHom F) (toBimHom G)
  exists_whisker {_ _ M N R _ _ _ _} η θ :=
    TensorCatBimodule.exists_moritaWhisker (bimod M) (bimod N) (bimod R)
      (toBimHomTransformation η) (toBimHomTransformation θ) _ fun _ ↦ rfl
  bimoduleComp c := BimoduleBalancedFunctor.moritaTriangle (bimodComposite c)
    (isBalancedDeligneKellyProduct_bimodComposite c)
  bimoduleComp_faces c := BimoduleBalancedFunctor.moritaTriangle_faces (bimodComposite c)
    (isBalancedDeligneKellyProduct_bimodComposite c)
  horizontal {_ _ _ _ _ _ _ _ _ c c'} F G H e he :=
    HorizontalComposite.moritaSquare (F := toBimHom F) (G := toBimHom G) (H := toBimHom H)
      (toHorizontalComposite c c' e he)
  horizontal_faces {_ _ _ _ _ _ _ _ _ c c'} F G H e he :=
    HorizontalComposite.moritaSquare_faces (F := toBimHom F) (G := toBimHom G) (H := toBimHom H)
      (toHorizontalComposite c c' e he)
  exists_horizontal_hom {_ _ _ _ _ _ _ _ _ c c'} F F₁ G G₁ H H₁ e he e₁ he₁ η θ ζ hζ :=
    HorizontalComposite.exists_moritaSquare_hom (F := toBimHom F) (G := toBimHom G)
      (H := toBimHom H) (F₁ := toBimHom F₁) (G₁ := toBimHom G₁) (H₁ := toBimHom H₁)
      (toHorizontalComposite c c' e he) (toHorizontalComposite c c' e₁ he₁)
      (η := toBimHomTransformation η) (θ := toBimHomTransformation θ)
      (ζ := toBimHomTransformation ζ)
      (isHorizontalTransformation_of_comp_eq c c' e e₁ he he₁ hζ)
  exists_unit x := moritaStrings.exists_unit x
  objProd T := TensorCatProduct.moritaPair (tensProduct T)
  objProd_faces T :=
    ⟨TensorCatProduct.moritaPair_fst _, TensorCatProduct.moritaPair_snd _,
      TensorCatProduct.moritaPair_mul _⟩
  objProd_swap T := (LevelCondition.restrGamma_constString swapPoints
      (TensorCatProduct.moritaPairLevel (tensProduct T))).trans
    (congrArg LevelCondition.constString
      (Subtype.ext (LevelData.pullback_exchange_ofProduct
        (TensorCatProduct.collageProduct (tensProduct T))) :
        (TensorCatProduct.moritaPairLevel (tensProduct T)).pullback (SegalGamma.colour swapPoints)
            OrderHom.id = TensorCatProduct.moritaPairLevel (tensProduct (productFlip T))))
  bimoduleProd X := BimoduleProduct.moritaPair (toBimoduleProduct X)
  bimoduleProd_faces X :=
    ⟨BimoduleProduct.moritaPair_fst _, BimoduleProduct.moritaPair_snd _,
      BimoduleProduct.moritaPair_mul _, BimoduleProduct.moritaPair_source _,
      BimoduleProduct.moritaPair_target _⟩
  functorProd {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F F' H} _ he :=
    FunctorProduct.moritaPair (F := toBimHom F) (F' := toBimHom F') (H := toBimHom H)
      (toFunctorProduct he)
  functorProd_faces {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F F' H} _ he :=
    let h : FunctorProduct _ _ (toBimHom F).obj (toBimHom F').obj (toBimHom H).obj :=
      toFunctorProduct he
    ⟨h.moritaPair_fst, h.moritaPair_snd, h.moritaPair_mul, h.moritaPair_source,
      h.moritaPair_target, h.moritaPair_left, h.moritaPair_right⟩
  exists_prod_hom _ _ η η' ζ hz :=
    ⟨FunctorProduct.moritaPairMap (η := toBimHomTransformation η)
        (η' := toBimHomTransformation η') (ζ := toBimHomTransformation ζ)
        (toFunctorProduct hz.1) (toFunctorProduct hz.2.1)
        (isExternalTransformation_of_isProductTransformation hz),
      FunctorProduct.moritaPairMap_fst _ _ _, FunctorProduct.moritaPairMap_snd _ _ _,
      FunctorProduct.moritaPairMap_mul _ _ _, FunctorProduct.moritaPairMap_fixesEnds _ _ _⟩

end BraidedDualizability.TensModel

end
