import Canon.TangleGeneral.Continuous.Proofs.Marked.OpenModel
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairLocal
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairOpen

/-!
# Smooth families of pair members up to trimming model continuous ones

Having only extrema and being a pair member up to trimming are conditions on members and their
values, open along families of marked members with framed height.  So the smooth families of such
members, and of members with both, model the continuous ones.

## Main results

* `TangleGeneral.Generation.isWeakEquivalence_restrictPointwise_extrema`: only extrema.
* `TangleGeneral.Generation.isWeakEquivalence_restrictPointwise_pairUpTo`: pair members.
* `TangleGeneral.Generation.isWeakEquivalence_restrictPointwise_extrema_pairUpTo`: both.
-/

open Set Canon.Bordism HigherBord
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k 1)) (K : Fin (k + 1) → ℕ)

/-- Having only extrema as a condition on members and their values. -/
def IsExtremaOn (μ : FamilyMember (k + 1) 1 K)
    (u : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)) : Prop :=
  ∀ e w, u e = some w → (extremaCondition k).Good μ.union e w

variable {π K}

/-- At members it is having only extrema. -/
theorem isExtremaOn_iff {μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K} :
    IsExtremaOn K μ.base (markValue μ) ↔ IsMarkedAt (extremaCondition k) μ :=
  ⟨fun h e z hz ↦ h e _ (by simp [markValue, hz]), fun h e w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact h e z hz⟩

/-- It is open. -/
theorem isOpenMemberCondition_isExtremaOn :
    IsOpenMemberCondition (framedCondition k) π (IsExtremaOn K) := by
  intro P _ _ _ _ v hv
  simpa only [isExtremaOn_iff] using isOpen_isMarkedAt_extremaCondition hv.isTangFamily

variable (π K)

/-- **Smooth families of members with only extrema model the continuous ones.** -/
theorem isWeakEquivalence_restrictPointwise_extrema :
    Canon.IsWeakEquivalence (restrictPointwise
      (markedModel (framedCondition k) isOpen_setOf_framedCondition π K)
      (IsMarkedAt (extremaCondition k))) := by
  have e : (fun μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K ↦
      IsExtremaOn K μ.base (markValue μ)) = IsMarkedAt (extremaCondition k) :=
    funext fun _ ↦ propext isExtremaOn_iff
  exact e ▸ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition
    isOpen_setOf_framedCondition isOpenMemberCondition_isExtremaOn

/-- **Smooth families of pair members up to trimming model the continuous ones.** -/
theorem isWeakEquivalence_restrictPointwise_pairUpTo :
    Canon.IsWeakEquivalence (restrictPointwise
      (markedModel (framedCondition k) isOpen_setOf_framedCondition π K)
      fun a ↦ IsPairUpTo a.base (markValue a)) :=
  isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition _
    (isOpenMemberCondition_isPairUpTo _)

/-- **So do those of pair members up to trimming with only extrema.** -/
theorem isWeakEquivalence_restrictPointwise_extrema_pairUpTo :
    Canon.IsWeakEquivalence (restrictPointwise
      (markedModel (framedCondition k) isOpen_setOf_framedCondition π K)
      fun a ↦ IsMarkedAt (extremaCondition k) a ∧ IsPairUpTo a.base (markValue a)) := by
  have e : (fun μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K ↦
      IsExtremaOn K μ.base (markValue μ) ∧ IsPairUpTo μ.base (markValue μ)) =
      fun μ ↦ IsMarkedAt (extremaCondition k) μ ∧ IsPairUpTo μ.base (markValue μ) :=
    funext fun _ ↦ propext (and_congr_left' isExtremaOn_iff)
  exact e ▸ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition
    isOpen_setOf_framedCondition (Q := fun μ u ↦ IsExtremaOn K μ u ∧ IsPairUpTo μ u)
    fun hv ↦ (isOpenMemberCondition_isExtremaOn hv).inter
      (isOpenMemberCondition_isPairUpTo _ hv)

end TangleGeneral.Generation
