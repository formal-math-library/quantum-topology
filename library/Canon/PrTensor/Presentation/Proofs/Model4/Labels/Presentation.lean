import Canon.Lemmas.PrTensor.BrTensLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CompletionMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CompositionMatches
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataProducts
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Exhaustive
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularProducts
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.LabelsExhaust
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMapComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMapProducts
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Unit

/-!
# Cell data label a completion

Strict cells of a sub-4-category of `BrTens` that exhaust an injectively fibrant diagram of 4-uple
spaces, read in the globular parts of its levels, label a completion of the underlying 4-fold Segal
spaces.  So do cell data in a Segal diagram of strings of grids with boundary lifts: its cells
become points of the replaced grids.

## Main definitions and results

* `BraidedDualizability.BrTensModel.StrictCells4.IsExhaustive.labels`: the labels.
* `BraidedDualizability.BrTensModel.CellData4.exists_brTensLabels`: the labelled completion of the
  space of a diagram.
-/

universe u

noncomputable section

open CategoryTheory
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open PrTensor

namespace BraidedDualizability.BrTensModel

open GridDiagram

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

/-- Exhaustive strict cells of an injectively fibrant diagram of 4-uple spaces, with composites and
products, label a completion of the underlying 4-fold Segal spaces if vector spaces label a unit. -/
def StrictCells4.IsExhaustive.labels
    {X : Canon.GammaSpace.{u + 1} 4} {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {K : StrictCells4 S X} (hK : K.IsExhaustive) (hX : Canon.IsInjectivelyFibrant X)
    (i : ofGammaSpace X ⋙ underlyingSegal 4 ⟶ A) (hi : ∀ m, IsCompletion (i.app m))
    (hA : IsSymmetricMonoidalComplete A) (C : K.Composites) (P : K.Products)
    (hvect : TensorCat.IsUnitObj A
      (K.globular.labelObj ((completionMap i).app (1 : ℕ)) ⟨BrTensCat.vect k, S.obj_vect⟩)) :
    BrTensLabels S A :=
  have hφ : IsLabelMap (globularLevelι X 1) ((completionMap i).app (1 : ℕ)) :=
    isLabelMap_completionMap hX i hi (1 : ℕ)
  have hcomp := C.globular.matchesComposition
    ((completionMap i).app (1 : ℕ)) (hA.2 _) (hK.exists_labelOne hφ) (hK.exists_labelTwo hφ)
    (hK.exists_labelThree hφ) (hK.exists_labelFour hφ)
  { obj := K.globular.labelObj ((completionMap i).app (1 : ℕ))
    one := @labelOne _ _ _ _ _ K.globular ((completionMap i).app (1 : ℕ))
    two := @labelTwo _ _ _ _ _ K.globular ((completionMap i).app (1 : ℕ))
    three := @labelThree _ _ _ _ _ K.globular ((completionMap i).app (1 : ℕ))
    four := @labelFour _ _ _ _ _ K.globular ((completionMap i).app (1 : ℕ))
    obj_essSurj := hK.exists_labelObj hφ
    one_essSurj := hK.exists_labelOne hφ
    two_essSurj := hK.exists_labelTwo hφ
    three_essSurj := hK.exists_labelThree hφ
    four_surjective := hK.exists_labelFour hφ
    four_injective := hK.eq_of_labelFour hφ
    four_discrete := hK.isHomotopyDiscrete_labelFour hφ
    matchesComposition := hcomp
    symmetricMonoidal := hA.1
    complete_values := hA.2
    obj_vect := hvect
    matchesProduct := P.globular.matchesProduct (completionMap i) hA.1 hcomp.2.2.2.2.2.2.2.1 }

/-- The label of an object along a completion map, written out. -/
theorem StrictCells4.isUnitObj_globular_labelObj {X : Canon.GammaSpace.{u + 1} 4}
    {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (K : StrictCells4 S X)
    (i : ofGammaSpace X ⋙ underlyingSegal 4 ⟶ A) (v : S.Obj)
    (h : TensorCat.IsUnitObj A
      (objMap ((globularToUnderlying 4).app ((ofGammaSpace X).obj (1 : ℕ)) ≫ i.app (1 : ℕ))
        (K.globular.obj v))) :
    TensorCat.IsUnitObj A (K.globular.labelObj ((completionMap i).app (1 : ℕ)) v) :=
  h

/-- The point of a braided tensor category among the pushed cells is the point of its grid. -/
theorem CellLabels4.map_cells_obj (L : CellLabels4 S G) (X : S.Obj) :
    (L.cells.map G.constantPointMap).obj X = objectPoint (L.obj X) :=
  rfl

/-- In a completion of the space of a Segal diagram the pushed cell of vector spaces labels a
unit object. -/
theorem CellLabels4.Products.isUnitObj_vect_label {L : CellLabels4 S G} (d : L.Products)
    (hG : G.IsSegalGrid) {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (i : ofGammaSpace G.replacedGrids ⋙ underlyingSegal 4 ⟶ A)
    (hA : IsSymmetricMonoidalComplete A) :
    TensorCat.IsUnitObj A ((L.cells.map G.constantPointMap).globular.labelObj
      ((completionMap (X := G.replacedGrids) i).app (1 : ℕ)) ⟨BrTensCat.vect k, S.obj_vect⟩) := by
  -- As below, the space of the diagram is unfolded outside the types that quote it.
  have H : ∀ (Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4), G.upleSpace = Y →
      ∀ (i : Y ⋙ underlyingSegal 4 ⟶ A) (a : (globularObj (Y.obj (1 : ℕ))).Obj),
        HEq (objMap (globularι _) a) (objectPoint (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩)) →
        TensorCat.IsUnitObj A
          (objMap ((globularToUnderlying 4).app (Y.obj (1 : ℕ)) ≫ i.app (1 : ℕ)) a) := by
    rintro _ rfl i a ha
    exact d.isUnitObj_vect hG i hA a (eq_of_heq ha)
  refine (L.cells.map G.constantPointMap).isUnitObj_globular_labelObj i _ ?_
  refine H (ofGammaSpace G.replacedGrids) rfl i
    ((L.cells.map G.constantPointMap).globular.obj ⟨BrTensCat.vect k, S.obj_vect⟩) ?_
  exact heq_of_eq (L.map_cells_obj _)

/-- A Segal diagram of strings of grids with boundary lifts and cell data of a sub-4-category has
a completion labelled by the cells of that sub-4-category. -/
theorem CellData4.exists_brTensLabels (d : CellData4 S G) (hG : G.IsSegalGrid)
    (hB : G.HasBoundaryLifts) :
    ∃ (A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
      (i : ofGammaSpace G.replacedGrids ⋙ underlyingSegal 4 ⟶ A),
      (∀ m, IsCompletion (i.app m)) ∧ IsSymmetricMonoidalComplete A ∧
        Nonempty (BrTensLabels S A) := by
  -- The space is generalised before the completion is taken.
  have aux : ∀ Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, G.upleSpace = Y →
      ∃ (A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
        (i : Y ⋙ underlyingSegal 4 ⟶ A),
        (∀ m, IsCompletion (i.app m)) ∧ IsSymmetricMonoidalComplete A :=
    fun _ h ↦ h ▸ hG.exists_completion
  obtain ⟨A, i, hi, hA⟩ := aux (ofGammaSpace G.replacedGrids) rfl
  have hK := CellLabels4.isExhaustive_map_constantPointMap hG hB d.exhaustive
  exact ⟨A, i, hi, hA, ⟨hK.labels
    hG.isSegalClassified.isInjectivelyFibrant_replacedGrids i hi hA
    (d.composites.cells.map G.constantPointMap) (d.products.cells.map G.constantPointMap)
    (d.products.isUnitObj_vect_label hG i hA)⟩⟩

end BraidedDualizability.BrTensModel

end
