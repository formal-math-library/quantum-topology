import Canon.RingTheory.CompleteIntersection.NumericalCriterion.Widening.Agreement
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

noncomputable section

universe u v

namespace Algebra.NumericalCriterionReduction

open IsLocalRing

variable (O : Type u) [CommRing O] [IsLocalRing O]

/-- The reduction `A ↦ A/𝔪_O A` maps `C_O` into `C_k`: if `A` is an object of `C_O`, then its
special fibre `A/𝔪_O A` is an object of `C_k`, where `k` is the residue field of `O`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.9, unnumbered.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
theorem isCompleteLocalNoetherian_specialFibre {A : Type v} [CommRing A] [Algebra O A]
    (hA : IsCompleteLocalNoetherian O A) :
    IsCompleteLocalNoetherian (ResidueField O) (CommAlgCat.SpecialFibre O A) := by
  let := hA.isLocalRing
  have := hA.isNoetherianRing
  have := hA.isAdicComplete
  obtain ⟨hloc, -⟩ :=
    (NumericalCriterionAgreement.surjective_residue_iff O A).1 hA.surjective_residue
  have hJ : (maximalIdeal O).map (algebraMap O A) ≤ maximalIdeal A :=
    map_maximalIdeal_le (algebraMap O A)
  have : Nontrivial (CommAlgCat.SpecialFibre O A) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
  let hB : IsLocalRing (CommAlgCat.SpecialFibre O A) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal A).map (algebraMap A (CommAlgCat.SpecialFibre O A)) =
      maximalIdeal (CommAlgCat.SpecialFibre O A) :=
    map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine
    { isLocalRing := hB
      isNoetherianRing := inferInstance
      isAdicComplete := ?_
      surjective_residue := ?_ }
  · rw [← hmax, IsAdicComplete.map_algebraMap_iff]
    have hsurj : Function.Surjective (Algebra.linearMap A (CommAlgCat.SpecialFibre O A)) :=
      Ideal.Quotient.mk_surjective
    refine
      { toIsHausdorff := IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal A).ne_top
        toIsPrecomplete := AdicCompletion.of_surjective_iff.1 fun y ↦ ?_ }
    obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal A) hsurj y
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A z
    exact ⟨_, (AdicCompletion.map_of _ _ a).symm⟩
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨o, ho⟩ := hA.surjective_residue (Ideal.Quotient.mk (maximalIdeal A) a)
    refine ⟨residue O o, ?_⟩
    rw [Ideal.Quotient.eq] at ho ⊢
    rw [← hmax]
    have h := Ideal.mem_map_of_mem (algebraMap A (CommAlgCat.SpecialFibre O A)) ho
    rwa [map_sub] at h
