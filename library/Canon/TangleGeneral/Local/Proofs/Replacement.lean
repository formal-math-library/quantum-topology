import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Local maps and Segal spaces with Kan levels

The cobar construction of an `N`-uple Segal space with Kan levels is an injectively fibrant one,
and coherent transformations into the space are the maps into its cobar construction.  So local
maps are seen as equivalences by coherent transformations into every Segal space with Kan levels.

## Main results

* `TangleGeneral.Local.isTarget_replacement`: the cobar construction is a target.
* `TangleGeneral.Local.IsLocal.isWeakEquivalence_coherentNat_precomp`: local maps and coherent
  transformations.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {X Y : Diagram N} {C : NUpleSimplicialSpace.{0} N}

/-- The cobar construction of a Segal space with Kan levels is a target. -/
theorem isTarget_replacement (hC : IsNUpleSegal C) (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    IsTarget (Canon.InjectiveReplacement.obj C) where
  fibrant := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  segal :=
    (show Canon.MultiSimplicialSpace.IsNUpleSegalSpace C from
      ⟨hK, fun i k ↦ HigherCat.Bridge.canon_isSegalSpace (hC i k)⟩).of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit C)
      (Canon.InjectiveReplacement.isInjectivelyFibrant hK).kanComplex_obj

/-- Coherent transformations into a Segal space with Kan levels see a local map as a weak
equivalence. -/
theorem IsLocal.isWeakEquivalence_coherentNat_precomp {α : X ⟶ Y} (hα : IsLocal α)
    (hC : IsNUpleSegal C) (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp α C) := by
  rw [HigherCat.Bridge.precomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hα _ (isTarget_replacement hC hK))).comp
      (isWeakEquivalence_of_isIso _))

end TangleGeneral.Local
