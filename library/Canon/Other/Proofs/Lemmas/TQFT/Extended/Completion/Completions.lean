import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.Existence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreSwallowtail
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedCalabiYau

/-!
# Coherent completions

Given coherence of cusps, precoherent cell data in any symmetric monoidal bicategory are coherent:
the further relations hold in the bicategory presented by the relations of precoherence and are
carried over by evaluation. So an evaluation with adjoints on both sides and any cusp extend to
coherent cell data.

## Main results

* `Bord2.Oriented.CellData.IsPrecoherent.isCoherent`.
* `Bord2.Oriented.hasCompletions`.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation.Free

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- Precoherent cell data are coherent. -/
theorem CellData.IsPrecoherent.isCoherent (hcoh : Pre.CuspCoherence) {D : CellData M}
    (hD : D.IsPrecoherent) : D.IsCoherent where
  cupSaddle := hD.cupSaddle
  cupSaddleEv := hD.cupSaddleEv
  saddleCap := hD.saddleCap
  saddleCapEv := hD.saddleCapEv
  swallowtail := hD.swallowtail
  swallowtailRev := hD.swallowtailRev
  swallowtailEv := congrArg (evalCell (D.toPreModel hD)) (Pre.swallowtailEv hcoh)
  swallowtailEvRev := congrArg (evalCell (D.toPreModel hD)) (Pre.swallowtailEvRev hcoh)
  cuspFlipPlus := hD.cuspFlipPlus
  cuspFlipPlusRev := congrArg (evalCell (D.toPreModel hD)) (Pre.flipRev hcoh)
  cuspFlipMinus := congrArg (evalCell (D.toPreModel hD)) (Pre.flip_turned hcoh)
  cuspFlipMinusRev := congrArg (evalCell (D.toPreModel hD)) (Pre.flipRev_turned hcoh)
  cuspPlus_hom_inv := hD.cuspPlus_hom_inv
  cuspPlus_inv_hom := hD.cuspPlus_inv_hom
  cuspMinus_hom_inv := hD.cuspMinus_hom_inv
  cuspMinus_inv_hom := hD.cuspMinus_inv_hom

/-- An evaluation with adjoints on both sides and any cusp extend to coherent cell data. -/
theorem hasCompletions (hcoh : Pre.CuspCoherence) : HasCompletions M := by
  intro X X' ev R adj hL hz p
  obtain ⟨θ, cup, q, h⟩ := exists_isPrecoherent adj hL hz p
  exact ⟨θ, cup, q, h.isCoherent hcoh⟩

end Canon.Bord2.Oriented
