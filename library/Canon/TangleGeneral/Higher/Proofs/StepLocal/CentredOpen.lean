import Canon.TangleGeneral.Higher.Proofs.StepLocal.CentredPatch
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchCondition

/-!
# Being old or patched between the centres is an open condition

The new points are horizontal, so they lie between the
centres of the outer intervals, and a member is old when it is old there.  So being old, or having
an aligned Morse patch between the centres, is an open condition on the members of a marked
family.

## Main results

* `TangleGeneral.Higher.isOldNearCentre_iff_forall`: old near the centres is old.
* `TangleGeneral.Higher.isOpenMemberCondition_isOldOrCentred`: the openness.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Continuous
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)} {K : Fin (k + (n + 1)) → ℕ}

/-- A member is old when it is old near the centres. -/
theorem isOldNearCentre_iff_forall {P : Type} [TopologicalSpace P]
    {v : P → TangMember (markProj π (Mark k n)) K} (hv : IsMarkedFamily G v) (s : P) :
    IsOldNearCentre (filtrationCondition k n j) (v s).base (markValue (v s)) ↔
      ∀ e ∈ (v s).base.part 0, ¬ IsNewPointIn (filtrationCondition k n j) (v s) e := by
  rw [isOldNearCentre_iff]
  refine ⟨fun h e he hnew ↦ ?_, fun h y _ hy ↦ h _ hy⟩
  obtain ⟨e₁, y⟩ := e
  obtain rfl : e₁ = 0 := hv.isTangFamily.fst_eq_zero s (e₁, y) (mem_iUnion.2 ⟨0, he⟩)
  exact h y (mem_centredBox_of_new hv.isTangFamily he hnew) he hnew

/-- **Being old or patched between the centres is an open condition on members.** -/
theorem isOpenMemberCondition_isOldOrCentred :
    IsOpenMemberCondition (K := K) G π (IsOldOrCentred (filtrationCondition k n j) j) := by
  intro P _ _ _ _ v hv
  have hpatch : IsOpen {s | HasMorsePatchOn j (timesOfMember (v s).base)
      (centredBox (v s).base.lo (v s).base.hi)} := isOpenMemberCondition_hasMorsePatchOn hv
  have hold : IsOpen {s | IsOldNearCentre (filtrationCondition k n j) (v s).base
      (markValue (v s))} :=
    isOpenMemberCondition_isOldNearCentre (isOpenCondition_filtrationCondition k n j) hv
  convert hold.union hpatch using 1
  exact Set.ext fun s ↦ isOldOrCentred_iff.trans
    (or_congr_left (isOldNearCentre_iff_forall hv s).symm)

end TangleGeneral.Higher
