import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFamily

/-!
# Chosen components over chosen ones

The components of a space which lie over chosen components along a map are the base change of
these.

## Main results

* `TangleGeneral.DimensionOne.isPullback_componentsLift`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The components over chosen ones along a map are the base change of these. -/
theorem isPullback_componentsLift {A A' : SSet.{0}} (m : A ⟶ A') (P : Set (SSet.π₀ A')) :
    IsPullback (componentsLift P ((componentsSubcomplex A (SSet.mapπ₀ m ⁻¹' P)).ι ≫ m) fun x ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ x)
      (componentsSubcomplex A (SSet.mapπ₀ m ⁻¹' P)).ι (componentsSubcomplex A' P).ι m := by
  refine ⟨⟨Canon.componentsLift_ι _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ componentsLift _ s.snd fun x ↦ ?_) (fun s ↦ ?_)
    (fun s ↦ Canon.componentsLift_ι _ _ _) (fun s n _ h ↦ ?_)⟩⟩
  · rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← s.condition,
      NatTrans.comp_app_apply]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex P _
  · refine (cancel_mono (componentsSubcomplex A' P).ι).1 ?_
    rw [Category.assoc, Canon.componentsLift_ι, ← Category.assoc, Canon.componentsLift_ι]
    exact s.condition.symm
  · refine (cancel_mono (componentsSubcomplex A _).ι).1 ?_
    rw [h, Canon.componentsLift_ι]

end TangleGeneral.DimensionOne
