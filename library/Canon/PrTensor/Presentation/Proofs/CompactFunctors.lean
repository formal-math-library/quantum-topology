/-
Adjoints of the compact preserving functors between bimodule categories of fusion type.
-/
import Canon.BraidedDualizability.BrFusExistence.Proofs
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.BrFusParents
import Canon.PrTensor.Presentation.Statements

/-!
# Adjoints of compact preserving functors: the proof

* `PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved`:
  compact preserving centered bimodule functors have both adjoints, so `BrFus` is fully
  dualizable.
-/

namespace PrTensor

open CategoryTheory HigherCat BraidedDualizability

universe u

/-- Compact preserving centered bimodule functors between finite semisimple centered bimodule
categories have compact preserving adjoints on both sides, and `BrFus` exists and is fully
dualizable.

Route: Theorem 5.21. The source follows Douglas, Schommer-Pries and Snyder, Proposition 3.4.1: the
functor restricts to compact objects, whose adjoints extend to the ind-completions
(`Canon.IsIndFiniteSemisimple.exists_adjoints`), and Corollary 4.3 makes them centred
(`Canon.exists_bicategoryAdjunction_left`, `Canon.exists_bicategoryAdjunction_right`); together
these are `BraidedDualizability.FunctorAdjoints.exists_adjoints`, and inside `BrFus`
`BraidedDualizability.FunctorAdjoints.exists_adjoints_three`. Full dualizability follows with
Theorem 5.16: duals of objects are `BraidedDualizability.Objects.admitsAdjoints_one`, adjoints of
1-morphisms `BraidedDualizability.LevelOne.admitsAdjointCells_one_of_labelEnds` and adjoints of
2-morphisms `BraidedDualizability.admitsAdjointCells_two`, together
`BraidedDualizability.BrTensModel.hasDuals_of_isBrFus`, used in
`BraidedDualizability.BrTensModel.adjunctions_and_brFus_hasDuals_of_exists`. Departures: for the
first two the source cites general results on `E₂`-algebras, and here they are built directly; for
the third it cites Theorem 5.13, and here the dual is computed from finite semisimple data. That
`BrFus` exists is `BraidedDualizability.exists_brFus_proved`, from a model in place of the cited
constructions of Morita categories; no other sub-4-category is `BrFus`
(`BraidedDualizability.BrTensModel.eq_brFus`). -/
theorem exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved (k : Type u)
    [Field k] [CharZero k] :
    (∀ (A B : BrTensCat k) (C D : CentralAlg A B) (M N : CenteredBimod C D) (F : M ⟶ N),
        IsPrFusion k A.carrier → IsPrFusion k B.carrier →
        IsPrFusion k C.toTensCat.carrier → IsPrFusion k D.toTensCat.carrier →
        IsFiniteSemisimple k M.carrier → IsFiniteSemisimple k N.carrier →
        PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor →
        (∃ G : N ⟶ M, PreservesCompactObjects G.toHom.toBimoduleFunctor.toFunctor ∧
            Nonempty (Bicategory.Adjunction G F)) ∧
          ∃ G : N ⟶ M, PreservesCompactObjects G.toHom.toBimoduleFunctor.toFunctor ∧
            Nonempty (Bicategory.Adjunction F G)) ∧
      (∃ S : SubBrTens k, S.IsBrFus) ∧
        ∀ S : SubBrTens k, S.IsBrFus →
          (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
            IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B)) ∧
            ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4, IsSymmetricMonoidalComplete B →
              Nonempty (BrTensPresentation S B) → HasDuals B :=
  BrTensModel.adjunctions_and_brFus_hasDuals_of_exists (exists_brFus_proved k)

end PrTensor
