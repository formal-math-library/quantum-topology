import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCells

/-!
# Objects of the space of a diagram of strings with cell data of `Tens`

Each component of objects of the space contains the object of a tensor category.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace BrTensModel.Universe.GammaSpace

open Canon Canon.MultiSimplicialSpace Canon.GammaSpace BrTensModel.Universe.TensorMoritaDiagram
  PrTensor

namespace CellData

variable {k : Type u} [Field k] {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
  (d : CellData k P)


/-- Every component of objects is that of a tensor category. -/
theorem surjective_obj_cellsMap_anchoredMap (h : P.IsStringDiagram)
    (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p))
    (hS₁ : IsSegalAlong 1 (P.replacedStrings.level 1))
    (hS₀ : IsSegalAlong 0 (P.replacedColumns.level 1)) :
    Function.Surjective fun C : TensCat k ↦ SSet.π₀.mk
        ((d.cellsMap P.anchoredMap).obj C) := by
  intro c
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨x, hx⟩ := exists_π₀_mk_anchoredMap hS₁ hS₀ hK z
  obtain ⟨C, f, hf₁, hf₀⟩ := d.exists_obj x
  refine ⟨C, ?_⟩
  have := π₀_mk_anchoredMap_string hS₁ hS₀ h hK f
  rw [hf₁, hf₀] at this
  exact this.symm.trans hx

end CellData

end BraidedDualizability.TensModel

end
