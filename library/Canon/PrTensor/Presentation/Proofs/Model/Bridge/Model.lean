import Canon.PrTensor.Presentation.Proofs.Model.Bridge.LabelsProductNatural
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.LabelsUnit
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Symmetry

/-!
# A model is presented as `Tens` once its compositions match

If the functor on Segal's category of a model is the Morita category of algebras in `Pr`, it is
presented as `Tens`, with the cells of the model as labels, as soon as these labels compose as in
`Tens`.

## Main results

* `BraidedDualizability.TensModel.TensorModel.nonempty_tensPresentation`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor

namespace BraidedDualizability.TensModel.TensorModel

open BrTensModel.Universe

variable {k : Type u} [Field k] (T : TensorModel k)

/-- The products of the labels of a model are those of `Tens`, symmetrically and in every
dimension. -/
theorem matchesProduct :
    TensPresentation.MatchesProduct (ofGammaSpace T.category.space) T.cells.obj @T.cells.one
      @T.cells.two @T.cells.three :=
  have hS := T.isSymmetricMonoidalComplete.1
  have hX := T.isCompleteNFoldSegal_value
  ⟨T.cells.isSymmetricTensorFamily_objects T.monoidalProduct hS hX T.identity_obj
      T.map_objProd_swap,
    fun TC TD ↦ T.cells.isSymmetricTensorFamily_one T.monoidalProduct hS hX TC TD,
    fun E E' ↦ T.cells.isSymmetricTensorFamily_two T.monoidalProduct hS hX E E'⟩

/-- A model of the Morita category of algebras in `Pr` whose labels compose as in `Tens` is
presented as `Tens`. -/
theorem nonempty_tensPresentation
    (h : TensPresentation.MatchesComposition (W := (ofGammaSpace T.category.space).obj (1 : ℕ))
      T.cells.obj @T.cells.one @T.cells.two @T.cells.three)
    (hT : IsMoritaPr k 1 (ofGammaSpace T.category.space)) :
    Nonempty (TensPresentation k (ofGammaSpace T.category.space)) :=
  have hX := T.isInjectivelyFibrant
  have hc := T.isCompleteNFoldSegal_value
  ⟨{ obj := T.cells.obj
     one := @T.cells.one
     two := @T.cells.two
     three := @T.cells.three
     cells := ⟨TensCells.exists_isEquivalentObj_obj hc T.exhaustive,
       TensCells.exists_isEquivalentObj_bimodule hX hc T.exhaustive,
       TensCells.exists_isEquivalentObj_functor hX hc T.exhaustive,
       TensCells.exists_isEquivalentObj_transformation hX hc T.exhaustive,
       TensCells.eq_of_isEquivalentObj_three hX hc T.exhaustive,
       TensCells.isHomotopyDiscrete_transformations hX T.exhaustive⟩
     labelsIdentities := T.labelsIdentities
     matchesComposition := h
     monoidal := T.isSymmetricMonoidalComplete
     obj_vect := T.isUnitObj_vect
     matchesProduct := T.matchesProduct
     isMoritaPr := hT }⟩

end BraidedDualizability.TensModel.TensorModel

end
