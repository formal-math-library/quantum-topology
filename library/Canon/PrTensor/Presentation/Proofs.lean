/-
Full dualizability of the Morita theory of braided fusion categories.
-/
import Canon.BraidedDualizability.BrFusExistence.Proofs
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.BrFusParents
import Canon.PrTensor.Presentation.Statements

/-!
# Full dualizability of `BrFus`: the proof

* `PrTensor.exists_isBrFus_and_brFus_hasDuals_proved`: `BrFus` exists and is fully dualizable.
-/

namespace PrTensor

open CategoryTheory HigherCat BraidedDualizability

universe u

/-- `BrFus` exists as a presented space and is fully dualizable.

Route: the published proof is the existence of the sub-4-category (Definition-Proposition 4.8)
with Theorems 5.16 and 5.21. Existence is `BraidedDualizability.exists_brFus_proved`, whose
departures it carries; duals are `BraidedDualizability.BrTensModel.hasDuals_of_isBrFus`, used
through `BraidedDualizability.BrTensModel.brFus_hasDuals_of_exists`. For parts (1) and (2) of
Theorem 5.16 the source cites Lurie, Calaque and Scheimbauer, and Gwilliam and Scheimbauer.
Departure: these are not used; the dual is the braiding reverse
(`BraidedDualizability.Objects.admitsAdjoints_one`) and the adjoints are the opposite algebras
(`BraidedDualizability.LevelOne.admitsAdjointCells_one_of_labelEnds`,
`BraidedDualizability.LevelOne.exists_adjunctions_point`,
`BraidedDualizability.LevelOne.exists_adjunctions_copoint`). Part (3) is
`BraidedDualizability.admitsAdjointCells_two`, where the centered dual of Proposition 5.17 is
`Canon.CenteredBimodule.dual`, its composites (Proposition 5.18 and Corollary 3.15) are
`Canon.CenteredBimodule.dualComposition` and `Canon.CenteredBimodule.exists_isComposite`, and the
adjunction (Lemma 5.19) is `Canon.CenteredBimodule.IsFiniteSemisimple.exists_adjunction_dual`.
Departure: for the dual of a bimodule category the source cites Theorem 5.13; here it is computed
directly from finite semisimple data. Theorem 5.21, from Douglas, Schommer-Pries and Snyder, is
`BraidedDualizability.FunctorAdjoints.exists_adjoints_three`, carried to the space by
`BraidedDualizability.admitsAdjointCells_three`; the adjoints are centered functors (Corollary 4.3)
by `Canon.exists_bicategoryAdjunction_right` and `Canon.exists_bicategoryAdjunction_left`. -/
theorem exists_isBrFus_and_brFus_hasDuals_proved (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
        IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B) ∧ HasDuals B) ∧
        ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4, IsSymmetricMonoidalComplete B →
          Nonempty (BrTensPresentation S B) → HasDuals B :=
  BrTensModel.brFus_hasDuals_of_exists (exists_brFus_proved k)

end PrTensor
