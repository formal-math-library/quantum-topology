import Canon.Lemmas.PrTensor.Proofs.Labelling.Transport
import Canon.PrTensor.Presentation.Proofs.Model4.Small.BrFusClasses
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Complete

/-!
# A presented BrFus in the universe of the field

A space of any larger universe presented as BrFus has small classes of cells, so it collapses onto
a diagram of simplicial sets in the universe of the field, and this diagram is again a symmetric
monoidal complete 4-fold Segal space presented as BrFus.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_small_presentation`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat PrTensor

namespace BraidedDualizability.BrTensModel.Small

/-- A space presented as BrFus one universe above the field gives one in the universe of the
field. -/
theorem exists_small_presentation {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsBrFus)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (P : BrTensPresentation S A) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
      IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B) := by
  obtain ⟨B, r, hK, hK', hr⟩ := exists_smallGammaModel.{u, u + 1} A P.monoidal
    (hasSmallClasses_of_isBrFus P hS)
  have h : IsLevelwiseEquivalent A B := (isLevelwiseEquivalent_of_eqvGen (.rel _ _ ⟨r, hr⟩)).trans
    (isLevelwiseEquivalent_of_isBijective (fun m => UTrans.down (B.obj m)) (fun _ _ _ _ => rfl)
      fun _ => UTrans.isBijective_down _)
  exact ⟨B, isSymmetricMonoidalComplete_of_ulift
      (isSymmetricMonoidalComplete_target r hK' hr P.monoidal),
    Transport.nonempty_brTensPresentation_of_isLevelwiseEquivalent h.symm hK ⟨P⟩⟩

end BraidedDualizability.BrTensModel.Small
