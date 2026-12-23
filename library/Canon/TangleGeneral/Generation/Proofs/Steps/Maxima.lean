import Canon.TangleGeneral.Generation.Proofs.Exports
import Canon.TangleGeneral.Generation.Proofs.Steps.SignedReading

/-!
# The maxima are attached to the minima

A family of cell members with marked maxima at the origins attaches the cell with parameters to
the minima: every centred step inside the marked extrema reads its new families by turns with
signs at the centres, and the cell reads as the turns with signs at the origins.

## Main results

* `TangleGeneral.Generation.CellFamily.IsCentred.isAttached_maxima`: the attachment.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation.CellFamily.IsCentred

variable {k : ℕ} {W : Sub (Marked k)} {S : SSet.{0}} {E : CellFamily k S} (hE : E.IsCentred)
  (hsign : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
    markPairing (E.member u) (hE.originPoint u s).1 ≠ 0)

include hE hsign in
/-- **The maxima are attached to the minima by the cell of a family of marked maxima**, for a
centred step inside the extrema which includes locally in them, when the turns with signs at the
origins read the parameters and those at the centres each slot by weak equivalences. -/
theorem isAttached_maxima
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L),
      W.Mem (K := op (HigherCat.cellIndex (k + 1) (k + 1))) (l := L) (E.member u))
    (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ (minimaCurves k).Mem
      ((E.cellMap.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)))
    (h : IsCentredStep (isExactCondition_minimumPoint (k := k)) W) (hW : W ≤ maximaCurves k)
    (hloc : IsLocal (Sub.homOfLE hW)) (hρ : Canon.IsWeakEquivalence (hE.originSignedTurn hsign))
    (hr : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K),
      Canon.IsWeakEquivalence
        ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ h.signedReading hW K)) :
    IsAttached (cellBoundaryWithι k S)
      (attachingMap E.cellMap
        (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_minimumPoint)
          E.cellMap hcell))
      (Sub.lift E.cellMap W (E.mem_cellMap W hmem) ≫ Sub.homOfLE hW)
      (Sub.homOfLE (minimaCurves_le_maximaCurves k)) :=
  isAttached_maximaCurves E.cellMap (E.mem_cellMap W hmem) (hE.originSignedTurn hsign) hρ h hcell
    (h.signedReading hW) hW hloc hr fun _ _ z hz ↦ hE.signedReading_cellMap hsign h hW z hz

end TangleGeneral.Generation.CellFamily.IsCentred
