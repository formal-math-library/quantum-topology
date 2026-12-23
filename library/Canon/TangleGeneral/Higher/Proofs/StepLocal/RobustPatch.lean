import Canon.TangleGeneral.Higher.Proofs.StepLocal.CentredPatch
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchCondition

/-!
# The robust families of old or patched members

A member is old or patched after some trimming about the centres of its intervals exactly when it
is old or patched between these centres: its new points lie there, and a patch there reaches a
slightly larger box.  So the robust families of old or patched members are those of members old or
patched between the centres.

## Main results

* `TangleGeneral.Higher.exists_trimMember_isOldOrPatched_iff`: one member.
* `TangleGeneral.Higher.mem_robustUnion_oldOrPatchedSub_iff`: the robust families.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)} {K : Fin (k + (n + 1)) → ℕ}
  {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π (Mark k n)) K}
  (hv : IsMarkedFamily G v) (x : P)
include hv

/-- **Old or patched after some trimming** is old or patched between the centres. -/
theorem exists_trimMember_isOldOrPatched_iff :
    (∃ c ∈ Ioc (0 : ℝ) 1, IsOldOrPatched (filtrationCondition k n j) j
        ((markedCutModel G π).trimMember c (v x))) ↔
      IsOldOrCentred (filtrationCondition k n j) j (v x).base (markValue (v x)) := by
  have hv' := hv.isTangFamily.isMemberFamily
  have hlt := fun i a ↦ (Generation.lo_lt_hi_member (k := k + n) hv' x i a).1
  rw [isOldOrCentred_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine or_iff_not_imp_left.2 fun hold ↦ ?_
    obtain ⟨e, he, hnew⟩ : ∃ e ∈ (v x).base.part 0,
        IsNewPointIn (filtrationCondition k n j) (v x) e := by
      by_contra hno
      exact hold fun e he hnew ↦ hno ⟨e, he, hnew⟩
    rcases h with h | h
    · have hein := centredBox_subset_timesBox_trim hlt hc.1
        (mem_centredBox_of_new hv.isTangFamily he hnew)
      exact absurd ((isRegridInvariant_isNewPointIn G _ π _ _ (v x) e hein).2 hnew)
        (h e ⟨he, hein⟩)
    · exact (exists_trim_patch_iff hv.isTangFamily x).1 ⟨c, hc, h⟩
  · rintro (h | hpatch)
    · exact ⟨1, ⟨one_pos, le_rfl⟩, IsOldOrPatched.regrid (Or.inl h) _ _⟩
    · obtain ⟨c, hc, h⟩ := (exists_trim_patch_iff hv.isTangFamily x).2 hpatch
      exact ⟨c, hc, Or.inr h⟩

omit hv x in
/-- **The robust families of old or patched members** are those of members old or patched between
the centres. -/
theorem mem_robustUnion_oldOrPatchedSub_iff {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {l : ℕ} (v : ((markedCutModel G π).diagram.obj d) _⦋l⦌) :
    ((markedCutModel G π).trimming.robustUnion
        (oldOrPatchedSub π G (filtrationCondition k n j) j)).Mem v ↔
      ∀ s, IsOldOrCentred (filtrationCondition k n j) j (v.1 s).base (markValue (v.1 s)) :=
  (CutModel.mem_robustUnion_memberSub_iff (fun lo hi _ h ↦ IsOldOrPatched.regrid h lo hi)
    (hasBoxMargin_isOldOrPatched (isOpenCondition_filtrationCondition k n j))).trans
    (forall_congr' fun s ↦
      exists_trimMember_isOldOrPatched_iff (isFamily_markedCutModel_iff.1 v.2) s)

end TangleGeneral.Higher
