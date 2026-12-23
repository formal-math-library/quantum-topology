import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectGrids
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEnds
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPoint

/-!
# Braided tensor categories are all the objects

In the diagram of strings of Morita grids every string of length zero on a point over one colour is
joined by an invertible string to a given one at the grid of a braided tensor category, and the
image of one over no colour to that of vector spaces.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_obj`: the objects are exhausted.
* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_unit`: the unit is the category of
  vector spaces.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u

variable {k : Type u} [Field k]

namespace GridCondition

variable {C : GridCondition k}

/-- A morphism between the vertices of two strings of length zero on a point of both directions
joins them by an invertible string. -/
theorem exists_invertible_of_gridHom (x y : C.stringDiagram.cat 1 0 0 0)
    (F : GridHom (x.1 (0 : Fin 1)).1 (y.1 (0 : Fin 1)).1) :
    ∃ f : C.stringDiagram.cat 1 0 0 1,
      Universe.IsInvertibleString
          (C.stringDiagram.column (SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌)) f ∧
        (C.stringDiagram.restrS 1 0 0 (SimplexCategory.δ 1)).obj f = x ∧
        (C.stringDiagram.restrS 1 0 0 (SimplexCategory.δ 0)).obj f = y := by
  obtain ⟨f, h₁, h₀, -⟩ := exists_string_ends (C := C) (m := 1) (P := Fin 1) (Q := Fin 1) x y F
  obtain ⟨⟨s, z, ⟨es⟩, ⟨ez⟩⟩, ⟨t, w, ⟨et⟩, ⟨ew⟩⟩⟩ := exists_inverses_point (C := C) f
  have e {b b' : SimplexCategory} (g : b' ⟶ b) :
      (C.stringDiagram.map (X := (SegalGamma.mk 1, op ⦋0⦌, op ⦋0⦌, op b))
        (Y := (SegalGamma.mk 1, op ⦋0⦌, op ⦋0⦌, op b')) (𝟙 _, 𝟙 _, 𝟙 _, g.op)).toFunctor =
      restrictVertices (C := C) g.toOrderHom :=
    C.map_lengths (SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌) g
  refine ⟨f, ⟨⟨s, z, ?_, ?_⟩, ⟨t, w, ?_, ?_⟩⟩, ?_, ?_⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj s) (e (SimplexCategory.δ (n := 1) 2))) ≪≫ es⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj s) (e (SimplexCategory.δ (n := 1) 1))) ≪≫ ez ≪≫
      eqToIso (congrArg (fun F ↦ F.obj z) (e (SimplexCategory.σ (n := 0) 0))).symm⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj t) (e (SimplexCategory.δ (n := 1) 0))) ≪≫ et⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj t) (e (SimplexCategory.δ (n := 1) 1))) ≪≫ ew ≪≫
      eqToIso (congrArg (fun F ↦ F.obj w) (e (SimplexCategory.σ (n := 0) 0))).symm⟩
  · exact (congrArg (fun F ↦ F.obj f) (e (SimplexCategory.δ (n := 0) 1))).trans h₁
  · exact (congrArg (fun F ↦ F.obj f) (e (SimplexCategory.δ (n := 0) 0))).trans h₀

end GridCondition

namespace moritaGridCondition

/-- Every vertex over one colour is joined by an invertible string to that of a braided tensor
category, whatever strings `y X` are chosen at the grids of these. -/
theorem exists_obj (y : PrTensor.BrTensCat k → (moritaGridCondition k).stringDiagram.cat 1 0 0 0)
    (hy : ∀ X, ((y X).1 (0 : Fin 1)).1 = GridData.ofPlane (objPlane X (Fin 1)))
    (x : (moritaGridCondition k).stringDiagram.cat 1 0 0 0) :
    ∃ (X : PrTensor.BrTensCat k) (f : (moritaGridCondition k).stringDiagram.cat 1 0 0 1),
      Universe.IsInvertibleString
          ((moritaGridCondition k).stringDiagram.column (SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌)) f ∧
        ((moritaGridCondition k).stringDiagram.restrS 1 0 0 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaGridCondition k).stringDiagram.restrS 1 0 0 (SimplexCategory.δ 0)).obj f = y X := by
  obtain ⟨X, F, -⟩ := (x.1 (0 : Fin 1)).2.2.exists_gridHom_objPlane
  exact ⟨X, GridCondition.exists_invertible_of_gridHom x (y X) ((hy X).symm ▸ F)⟩

/-- The image of a vertex over no colour is joined by an invertible string to that of vector
spaces. -/
theorem exists_unit (y : (moritaGridCondition k).stringDiagram.cat 1 0 0 0)
    (hy : (y.1 (0 : Fin 1)).1 = GridData.ofPlane (objPlane (PrTensor.BrTensCat.vect k) (Fin 1)))
    (x : (moritaGridCondition k).stringDiagram.cat 0 0 0 0) :
    ∃ f : (moritaGridCondition k).stringDiagram.cat 1 0 0 1,
      Universe.IsInvertibleString
          ((moritaGridCondition k).stringDiagram.column (SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌)) f ∧
        ((moritaGridCondition k).stringDiagram.restrS 1 0 0 (SimplexCategory.δ 1)).obj f =
          ((moritaGridCondition k).stringDiagram.restrG unitMap 0 0 0).obj x ∧
        ((moritaGridCondition k).stringDiagram.restrS 1 0 0 (SimplexCategory.δ 0)).obj f = y := by
  refine GridCondition.exists_invertible_of_gridHom _ y ?_
  have h : (x.1 (0 : Fin 1)).1.pullback (colourMap unitMap) OrderHom.id OrderHom.id =
      (y.1 (0 : Fin 1)).1 :=
    ((x.1 (0 : Fin 1)).2.2.pullback_eq_ofPlane_vect (fun i ↦ i.elim0) OrderHom.id
      OrderHom.id).trans hy.symm
  exact h ▸ GridHom.id _

end moritaGridCondition

end BraidedDualizability.BrTensModel
