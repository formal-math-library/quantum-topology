import Canon.CobordismGeneral.Values.Proofs.CapGood.CounitTriple
import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable
import Canon.TangleGeneral.Values.Proofs.CapGood.Fibrations
import Canon.TangleGeneral.Values.Proofs.PlaneAdjoints

/-!
# The second short edge over a unit is a counit, in three directions of a target

Three adjacent directions of a target of the tangle hypothesis form an injectively fibrant Segal
space, complete in the last two directions and with adjoints for its 2-morphisms; the first may be
a delooping direction.  In such a diagram let a square of the first two directions at last index
zero carry a unit and be the first short edge of a triangle whose square over an edge of the first
direction carries a unit.  Then the second short edge carries a counit.

## Main results

* `TangleGeneral.Values.isCounitSquare_of_cap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange (tripleCells isTripleSegal_tripleCells)
open CobordismGeneral.Values (zeroColumn isSegalSpace_plane_row isSegalSpace_plane_column
  IsCounitSquare)

noncomputable section

namespace TangleGeneral.Values

variable {V : Local.Diagram 3}

/-- Over an edge of the first direction the cells of three directions are the cells of the last
two. -/
theorem tripleCells_obj_edge (V : Local.Diagram 3) :
    (tripleCells V).obj (op ⦋1⦌) = NUpleSimplicialSpace.cells 2 V :=
  congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin 3 → SimplexCategory) ↦
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ V))
    (CobordismGeneral.DualPart.cellIndexFunctor_replaceOne (i := 0) (j := 2) (by omega))

/-- The column of edges over an edge is complete when the middle direction is. -/
theorem isCompleteSegalSpace_zeroColumn_tripleCells (h : SatisfiesCSS V 1) :
    IsCompleteSegalSpace (zeroColumn ((tripleCells V).obj (op ⦋1⦌))) := by
  rw [tripleCells_obj_edge]
  have h' : IsCompleteSegalSpace ((Prod.sectL SimplexCategory (⦋0⦌ : SimplexCategory) ⋙
      cellIndexFunctor 2 3).op ⋙ V) := by
    rw [sectL_comp_cellIndexFunctor (by omega) (by omega) ⦋0⦌]
    have := h ((cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌))
    rwa [show zeroAfter (1 : Fin 3) ((cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌)) =
      (cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌) from funext fun i ↦ by fin_cases i <;> rfl] at this
  exact h'

/-- **The second short edge over a unit is a counit**, in three directions of which only the last
two are complete, the 2-morphisms having adjoints. -/
theorem isCounitSquare_of_cap (hF : Canon.IsInjectivelyFibrant V) (hS : IsNFoldSegal V)
    (h₁ : SatisfiesCSS V 1) (h₂ : SatisfiesCSS V 2) (hA : AdmitsAdjoints 2 V)
    {U : ((CobordismGeneral.Values.plane (tripleCells V) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (CobordismGeneral.Values.plane (tripleCells V)) 2}
    {Ub : ((((tripleCells V) _⦋1⦌) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {zb : levelPoint ((tripleCells V) _⦋1⦌) 2}
    (hU : IsUnitSquare (isSegalSpace_plane_row (isTripleSegal_tripleCells hS.1))
      (isSegalSpace_plane_column (isTripleSegal_tripleCells hS.1)) U z)
    (hb : IsUnitSquare ((isTripleSegal_tripleCells hS.1).row (op ⦋1⦌))
      ((isTripleSegal_tripleCells hS.1).column (op ⦋1⦌)) Ub zb)
    (h01 : edgeOf ((tripleCells V) _⦋1⦌) zb 0 1 = U) :
    IsCounitSquare (isSegalSpace_plane_row (isTripleSegal_tripleCells hS.1))
      (isSegalSpace_plane_column (isTripleSegal_tripleCells hS.1))
      (edgeOf ((tripleCells V) _⦋1⦌) zb 1 2) z := by
  have hrows : ∀ k a, IsCompleteSegalSpace (((tripleCells V).obj k).obj a) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cellsAt_row (by omega) (by omega) h₂
  have hedge : ∀ g, IsAdjointable (NUpleSimplicialSpace.cells 2 V) g :=
    (congrArg (fun Y ↦ ∀ g, IsAdjointable Y g) (cells_plane 1 V)).mp
      (isAdjointable_plane (j := 1) hA (CobordismGeneral.Values.satisfiesCSS_consIndex h₂ ⦋1⦌))
  rw [← tripleCells_obj_edge] at hedge
  have := fibration_squareColumns_tripleCells hF (op ⦋1⦌)
  have := fibration_squareColumns_tripleCells hF (op ⦋0⦌)
  exact CobordismGeneral.Values.isCounitSquare_edgeOf_one_two (isTripleSegal_tripleCells hS.1)
    hrows (isCompleteSegalSpace_zeroColumn_tripleCells h₁)
    (fun x y _ _ A ↦ CobordismGeneral.Values.exists_rightAdjoint_shape
      (isTripleSegal_tripleCells hS.1) hrows
      (CobordismGeneral.Exchange.edgeShape x y) hedge A) hU hb h01

end TangleGeneral.Values

end
