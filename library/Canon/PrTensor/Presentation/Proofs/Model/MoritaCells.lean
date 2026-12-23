import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.DataCells
import Canon.PrTensor.Presentation.Proofs.Model.ExactCells

/-!
# Images of the cells of cell data of `Tens`

The cells of cell data, anchored, have images in every space to which the anchored strings map,
where their composites and products again have the prescribed faces.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace BrTensModel.Universe.GammaSpace

open Canon Canon.MultiSimplicialSpace Canon.GammaSpace PrTensor

/-- A map from the anchored strings to a space commutes with maps of pointed sets, on anchored
objects. -/
theorem map_levelMap_of_map {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
    {Z : GammaSpace.{u + 1} 3} (F : anchored P.stringSpace ⟶ Z) {m l : ℕ}
    {g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk l} {x : (P.stringSpace.level m).Object}
    {y : (P.stringSpace.level l).Object} (h : Object.map (P.stringSpace.levelMap g) x = y) :
    Object.map (Z.levelMap g) (Object.map (BrTensModel.Universe.mapLevel F m) (anchorObj x)) =
      Object.map (BrTensModel.Universe.mapLevel F l) (anchorObj y) :=
  (congrArg (fun G ↦ Object.map G (anchorObj x)) (TensCells.mapLevel_comp_levelMap F g)).trans
    (congrArg (Object.map (BrTensModel.Universe.mapLevel F l))
      ((map_anchorObj g x).trans (congrArg anchorObj h)))

namespace CellData

variable {k : Type u} [Field k] {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
  (d : CellData k P)

/-- The composites of bimodule functors that cell data supply. -/
def functorComposites (h : P.IsStringDiagram) : d.cells.FunctorComposites where
  identity_functor F := (d.transformationCell_id F).symm
  exists_comp_transformation η θ := ⟨_, d.isComposite_transformationPairCell η θ⟩
  comp F G := d.compCell F G
  isComposite_comp F G := d.isComposite_compCell F G
  exists_whisker η θ := d.exists_whiskerCell h η θ

/-- The composites along objects that cell data supply. -/
def bimoduleComposites : d.cells.BimoduleComposites where
  comp c := d.bimoduleCompCell c
  isComposite_comp c := d.isComposite_bimoduleCompCell c
  square e he := d.horizontalCell e he
  faces_square e he := d.faces_horizontalCell e he
  exists_cube e he e' he' η θ ζ hζ :=
    d.exists_horizontalTransformationCell e he e' he' η θ ζ hζ

/-- The products that cell data supply. -/
def productCells : d.cells.ProductCells where
  objProd T := d.objProdCell T
  faces_objProd T := d.faces_objProdCell T
  bimoduleProd E := d.bimoduleProdCell E
  faces_bimoduleProd E := d.faces_bimoduleProdCell E
  functorProd e he := d.functorProdCell e he
  faces_functorProd e he := d.faces_functorProdCell e he
  exists_productTransformation e e' η η' ζ h :=
    d.exists_externalTransformationCell e h.1 e' h.2.1 η η' ζ h

variable {Z : GammaSpace.{u + 1} 3} (F : anchored P.stringSpace ⟶ Z)

/-- The images of the cells of cell data in a space to which the anchored strings map. -/
def cellsMap : TensCells k Z :=
  d.cells.anchor.map F

/-- The images of the composites of bimodule functors. -/
def functorCompositesMap (h : P.IsStringDiagram) : (d.cellsMap F).FunctorComposites :=
  (d.functorComposites h).anchor.map F

/-- The images of the composites along objects. -/
def bimoduleCompositesMap : (d.cellsMap F).BimoduleComposites :=
  d.bimoduleComposites.anchor.map F

/-- The images of the products. -/
def productCellsMap : (d.cellsMap F).ProductCells :=
  d.productCells.anchor.map F

/-- The exchange of two points takes the pair of a product to that of the product with the
factors exchanged. -/
theorem map_objProd_swap {C C' Q : TensCat k} (T : TensCat.Product C C' Q) :
    Object.map (Z.levelMap swapPoints) ((d.productCellsMap F).objProd T) =
      (d.productCellsMap F).objProd (productFlip T) := by
  have h₀ : Object.map (P.stringSpace.levelMap swapPoints) (d.objProdCell T) =
      d.objProdCell (productFlip T) :=
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_swap T))
  exact map_levelMap_of_map F h₀

end CellData

end BraidedDualizability.TensModel

end
