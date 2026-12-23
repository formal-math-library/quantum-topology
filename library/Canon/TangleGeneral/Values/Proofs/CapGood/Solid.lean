import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.TangleGeneral.Targets.Proofs.Truncation
import Canon.TangleGeneral.Values.Proofs.CapGood.Counit
import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Exchange.Slice
import Canon.TangleGeneral.Values.Proofs.Mirror.Plane
import Canon.TangleGeneral.Values.Proofs.Three

/-!
# A cap, a lower and a reversed upper cap in a solid

A solid has its edge plane and its bottom plane, the last index at zero; an edge of the first is a
square of the second.  Let a universal cap in the edge plane have as first short edge on its top
the square of a universal cap in the bottom plane, and as second short edge the square of a corner
in the bottom plane read backwards in its last direction with the same top.  Then that corner is
a universal cap.

## Main definitions

* `TangleGeneral.Values.bottomPlane Y`: the last index at zero.
* `TangleGeneral.Values.edgeSquare`: an edge of the edge plane as a square of the bottom plane.

## Main results

* `TangleGeneral.Values.IsSolid.isCounitSquare_edgeSquare`
* `TangleGeneral.Values.IsSolid.isUniversalCap_reverse`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (IsUnitSquare)
open CobordismGeneral.Exchange (tripleCells)
open CobordismGeneral.Values (consIndex IsCounitSquare isUnitSquare_revSecond_iff
  cellsRevSecondIso isSegalSpace_revSpace isCompleteSegalSpace_revSpace slice_revDirections)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 3}

/-- The bottom plane of a solid: its last index at zero. -/
abbrev bottomPlane (Y : Local.Diagram 3) : Local.Diagram 2 :=
  (NUpleSimplicialSpace.truncation 2 1).obj Y

/-- The bottom plane of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_bottomPlane (hY : Canon.IsInjectivelyFibrant Y) :
    Canon.IsInjectivelyFibrant (bottomPlane Y) :=
  hY.of_adjunction ((CobordismLow.Slices.initAppendAdjunction 2).op.whiskerLeft SSet.{0})

/-- The bottom plane of a solid is a plane. -/
theorem IsSolid.isPlane_bottomPlane (hY : IsSolid Y) : IsPlane (bottomPlane Y) :=
  ⟨isInjectivelyFibrant_bottomPlane hY.fibrant, isNFoldSegal_truncation hY.segal,
    satisfiesCSS_truncation (i := (1 : Fin 2)) (hY.complete 0)⟩

/-- A plane read backwards in its second direction is a plane. -/
theorem IsPlane.reverse_snd {Z : Local.Diagram 2} (hZ : IsPlane Z) :
    IsPlane (Values.reverse 1 Z) where
  fibrant := isInjectivelyFibrant_reverse 1 hZ.fibrant
  segal := isNFoldSegal_reverse 1 hZ.segal
  complete k :=
    slice_revDirections (X := Z) 1 (zeroAfter 1 k) ▸ isCompleteSegalSpace_revSpace (hZ.complete k)

/-! ### The cells of the two planes -/

/-- The index of a cell over a simplex of the first direction at the last index zero. -/
abbrev planeCellIndex : SimplexCategory × SimplexCategory ⥤ (Fin 3 → SimplexCategory) :=
  (𝟭 SimplexCategory).prod (Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 2 3) ⋙
    CobordismGeneral.DualPart.replaceFunctor 0 3

/-- The index of a cell of the bottom plane. -/
theorem bottomIndex : cellIndexFunctor 1 2 ⋙ appendZeroFunctor 2 1 = planeCellIndex := by
  refine Functor.pi_ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-- The index of a square of the bottom plane is that of an edge of the edge plane. -/
theorem squareIndex :
    (consIndex (.mk 1) 2).obj ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)) =
      (appendZeroFunctor 2 1).obj ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋1⦌)) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The cells of the bottom plane are the cells at the last index zero. -/
def bottomCells (Y : Local.Diagram 3) :
    NUpleSimplicialSpace.cells 1 (bottomPlane Y) ≅
      CobordismGeneral.Values.plane (tripleCells Y) :=
  Functor.curry.mapIso ((prodOpEquiv SimplexCategory).inverse.isoWhiskerLeft
    (Functor.isoWhiskerRight (NatIso.op (eqToIso bottomIndex.symm)) Y)) ≪≫
  NatIso.ofComponents
    (fun q ↦ NatIso.ofComponents (fun a ↦ Iso.refl _) fun {a a'} θ ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rfl)
    fun {q q'} θ ↦ NatTrans.ext (funext fun a ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun t ↦ Y.map (Quiver.Hom.op
          ((CobordismGeneral.DualPart.replaceFunctor 0 3).map (Prod.mkHom θ.unop t))))
        ((cellIndexFunctor 2 3).map_id (a.unop, ⦋0⦌)))

/-- An edge of the edge plane as a square of the bottom plane. -/
def edgeSquare (e : levelPoint (NUpleSimplicialSpace.cells 1 (edgePlane Y)) 1) :
    (((NUpleSimplicialSpace.cells 1 (bottomPlane Y)) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  (Y.map (eqToHom (congrArg op squareIndex))).app (op ⦋0⦌) e

/-- The square of an edge, in three directions. -/
theorem bottomCells_edgeSquare
    (e : levelPoint (NUpleSimplicialSpace.cells 1 (edgePlane Y)) 1) :
    (((bottomCells Y).hom.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (edgeSquare e) =
      mapPoint (tripleSlice Y).inv e := by
  have h₁ : ((bottomCells Y).hom.app (op ⦋1⦌)).app (op ⦋1⦌) =
      Y.map (eqToHom (congrArg op (Functor.congr_obj bottomIndex (⦋1⦌, ⦋1⦌)))) := by
    refine (Category.comp_id _).trans (congrArg Y.map ?_)
    change ((eqToHom bottomIndex.symm).app (⦋1⦌, ⦋1⦌)).op = _
    rw [eqToHom_app, eqToHom_op]
  have h₂ : ((tripleSlice Y).inv.app (op ⦋1⦌)).app (op ⦋0⦌) =
      Y.map (eqToHom (congrArg op (Functor.congr_obj
        CobordismGeneral.Exchange.cellIndexFunctor_sectR_replace.symm (⦋1⦌, ⦋0⦌)))) := by
    refine congrArg Y.map ?_
    change
      ((eqToHom CobordismGeneral.Exchange.cellIndexFunctor_sectR_replace).app (⦋1⦌, ⦋0⦌)).op = _
    rw [eqToHom_app, eqToHom_op]
  have h₃ : Y.map (eqToHom (congrArg op squareIndex)) ≫
      Y.map (eqToHom (congrArg op (Functor.congr_obj bottomIndex (⦋1⦌, ⦋1⦌)))) =
      Y.map (eqToHom (congrArg op (Functor.congr_obj
        CobordismGeneral.Exchange.cellIndexFunctor_sectR_replace.symm (⦋1⦌, ⦋0⦌)))) :=
    (Y.map_comp _ _).symm.trans (congrArg Y.map (eqToHom_trans _ _))
  rw [h₁]
  exact ((NatTrans.comp_app_apply (Y.map (eqToHom (congrArg op squareIndex))) _ _ e).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌)) e)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) e).symm

/-! ### The caps -/

namespace IsSolid

variable (hY : IsSolid Y) (hA : AdmitsAdjoints 2 Y)
  {b : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (edgePlane Y)) _⦋0⦌}
  {l : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Y)) _⦋0⦌}

include hA in
/-- **The second short edge of a cap over a lower cap is a counit.** -/
theorem isCounitSquare_edgeSquare (hb : IsUniversalCap hY.isPlane_edgePlane b)
    (hl : IsUniversalCap hY.isPlane_bottomPlane l)
    (h01 : edgeSquare (edgeOf _ (capTop b) 0 1) = capBox l) :
    IsCounitSquare hY.isPlane_bottomPlane.isSegalSpace_row
      hY.isPlane_bottomPlane.isSegalSpace_column (edgeSquare (edgeOf _ (capTop b) 1 2))
      (capTop l) := by
  have hW := CobordismGeneral.Exchange.isTripleSegal_tripleCells hY.segal.1
  have h := TangleGeneral.Values.isCounitSquare_of_cap hY.fibrant hY.segal (hY.complete 0)
    (hY.complete 1) hA
    (hl.map (bottomCells Y).hom (CobordismGeneral.Values.isSegalSpace_plane_row hW)
      (CobordismGeneral.Values.isSegalSpace_plane_column hW))
    (hb.map (tripleSlice Y).inv (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌)))
    ((IsPinned.mapPoint_edgeOf (tripleSlice Y).inv
      (capTop b) 0 1).symm.trans
        ((bottomCells_edgeSquare _).symm.trans (congrArg _ h01)))
  rw [← IsPinned.mapPoint_edgeOf,
    ← bottomCells_edgeSquare] at h
  simpa [mapPoint, ← NatTrans.comp_app_apply] using
    h.map (bottomCells Y).inv hY.isPlane_bottomPlane.isSegalSpace_row
      hY.isPlane_bottomPlane.isSegalSpace_column

include hA in
/-- **The reversed upper cap is universal.** -/
theorem isUniversalCap_reverse (hb : IsUniversalCap hY.isPlane_edgePlane b)
    (hl : IsUniversalCap hY.isPlane_bottomPlane l)
    (u : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram
      (Values.reverse 1 (bottomPlane Y))) _⦋0⦌)
    (h01 : edgeSquare (edgeOf _ (capTop b) 0 1) = capBox l)
    (h12 : edgeSquare (edgeOf _ (capTop b) 1 2) = capBox u) (htop : capTop u = capTop l) :
    IsUniversalCap hY.isPlane_bottomPlane.reverse_snd u := by
  have hB := hY.isPlane_bottomPlane
  have h : IsCounitSquare hB.isSegalSpace_row hB.isSegalSpace_column
      (capBox (Y := Values.reverse 1 (bottomPlane Y)) u)
      (capTop (Y := Values.reverse 1 (bottomPlane Y)) u) :=
    (congrArg₂ (IsCounitSquare hB.isSegalSpace_row hB.isSegalSpace_column) h12 htop.symm).mp
      (hY.isCounitSquare_edgeSquare hA hb hl h01)
  exact ((isUnitSquare_revSecond_iff (fun a ↦ isSegalSpace_revSpace (hB.isSegalSpace_row a))
    hB.isSegalSpace_column).2 h).map
      (cellsRevSecondIso (1 : Fin 2) (bottomPlane Y) rfl).inv
      hB.reverse_snd.isSegalSpace_row hB.reverse_snd.isSegalSpace_column

end IsSolid

end TangleGeneral.Values

end
