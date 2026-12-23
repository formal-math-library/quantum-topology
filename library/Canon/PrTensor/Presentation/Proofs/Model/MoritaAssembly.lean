import Canon.PrTensor.Presentation.Proofs.TensPort.EdgeSegal
import Canon.PrTensor.Presentation.Proofs.TensPort.PipelineComplete
import Canon.PrTensor.Presentation.Proofs.TensPort.PipelineProperties
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StageSpaces
import Canon.Other.Proofs.HigherCategory.SegalSpace.FibrantSymmetricMonoidal
import Canon.PrTensor.Presentation.Proofs.Model.MoritaExhaustive
import Canon.PrTensor.Presentation.Proofs.Model.MoritaIdentities

/-!
# A space with the cells of `Tens` from cell data

Cell data in a diagram of strings that glues and splits give a symmetric monoidal complete 3-fold
Segal space, injectively fibrant, whose cells of tensor categories are exhaustive, compose and
multiply on the nose, and have identities and unit right up to a path.

* `BraidedDualizability.TensModel.TensorModel`: such a space with its cells;
* `BraidedDualizability.TensModel.CellData.modelOfMap`: the one of a map from the anchored strings;
* `BraidedDualizability.TensModel.CellData.tensorModel`: the one of cell data.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace

open Canon Canon.MultiSimplicialSpace PrTensor

/-- A symmetric monoidal complete 3-fold Segal space with cells of presentable tensor categories
that exhaust it, compose and multiply as these do, and have the regular bimodule categories,
identity functors and vector spaces as identities and unit. -/
structure TensorModel (k : Type u) [Field k] where
  /-- The symmetric monoidal 3-category. -/
  category : SymmetricMonoidalInfinityNCategory.{u + 1} 3
  /-- The cells of tensor categories and of their morphisms. -/
  cells : TensCells k category.space
  /-- The space is injectively fibrant. -/
  isInjectivelyFibrant : IsInjectivelyFibrant category.space
  /-- The cells exhaust the space. -/
  exhaustive : cells.IsExhaustive
  /-- Composites of functors and of transformations. -/
  functorComposition : cells.FunctorComposites
  /-- Composites along objects. -/
  bimoduleComposition : cells.BimoduleComposites
  /-- The products. -/
  monoidalProduct : cells.ProductCells
  /-- The identity functor is the identity up to a path. -/
  identity_bimodule {C D : TensCat k} (M : BimodCatB C D) :
    SSet.π₀.mk (MultiSimplicialSpace.identity (cells.bimodule M)) =
      SSet.π₀.mk (cells.functor (𝟙 M))
  /-- The regular bimodule category is the identity up to a path. -/
  identity_obj (C : TensCat k) :
    SSet.π₀.mk (MultiSimplicialSpace.identity (cells.obj C)) =
      SSet.π₀.mk (cells.bimodule (BimodCatB.regular C))
  /-- Vector spaces give the unit up to a path. -/
  unit (x : (category.space.level 0).Object) :
    SSet.π₀.mk (Object.map (category.space.levelMap ⟨fun i : Fin 0 ↦ i.elim0⟩) x) =
      SSet.π₀.mk (cells.obj (BrTensCat.vect k).toTensCat)
  /-- The exchange of two points takes the pair of a product to that of the exchanged product. -/
  map_objProd_swap {C C' Q : TensCat k} (T : TensCat.Product C C' Q) :
    Object.map (category.space.levelMap swapPoints) (monoidalProduct.objProd T) =
      monoidalProduct.objProd (productFlip T)

namespace CellData

variable {k : Type u} [Field k] {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
  (d : CellData k P)

/-- The model that a map from the anchored strings to a symmetric monoidal complete 3-fold Segal
space gives, when the images of the cells exhaust this space and the ends of every string over a
point go to one component. -/
def modelOfMap {Z : GammaSpace.{u + 1} 3} {F : GammaSpace.anchored P.stringSpace ⟶ Z}
    (h : P.IsStringDiagram) (hZ : IsInjectivelyFibrant Z)
    (hsym : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hF : JoinsEnds F)
    (hE : (d.cellsMap F).IsExhaustive) : TensorModel k :=
  have hc := hsym.isComplete 1
  { category := ⟨Z, hsym⟩
    cells := d.cellsMap F
    isInjectivelyFibrant := hZ
    exhaustive := hE
    functorComposition := d.functorCompositesMap F h
    bimoduleComposition := d.bimoduleCompositesMap F
    monoidalProduct := d.productCellsMap F
    identity_bimodule := d.identity_bimodule_cellsMap h hZ hc hE
    identity_obj := d.identity_obj_cellsMap hZ hc hE
    unit := d.unit_cellsMap hF hsym.toIsSymmetricMonoidalNFoldSegalSpace
    map_objProd_swap := d.map_objProd_swap F }

/-- The model given by cell data in a diagram of strings that glues and splits: the space of the
diagram with the cells of the data. -/
def tensorModel (h : P.IsStringDiagram) (hs : P.IsSegalDiagram) : TensorModel k :=
  have h₀ (m : ℕ) : IsSegalAlong 0 (P.replacedColumns.level m) :=
    hs.isSegalAlong_replacedColumns h m 0
  d.modelOfMap h
    (InjectiveReplacement.isInjectivelyFibrant (GammaSpace.kanComplex_classify_obj 0 h₀))
    (hs.isSymmetricMonoidalComplete_moritaSpace h h₀ (hs.isSymmetricMonoidal_moritaSpace h))
    (TensorMoritaDiagram.π₀_mk_anchoredMap_string (h.isSegalAlong_replacedStrings 1) (h₀ 1) h
      (GammaSpace.kanComplex_classify_obj 1 h.isSegalAlong_replacedStrings))
    (d.isExhaustive_cellsMap_anchoredMap h hs h₀)

include d in
/-- Cell data in a diagram of strings that glues and splits give a model. -/
theorem nonempty_tensorModel (h : P.IsStringDiagram) (hs : P.IsSegalDiagram) :
    Nonempty (TensorModel k) :=
  ⟨d.tensorModel h hs⟩

end CellData

end BraidedDualizability.TensModel

end
