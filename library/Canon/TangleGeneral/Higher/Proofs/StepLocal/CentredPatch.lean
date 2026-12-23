import Canon.TangleGeneral.Continuous.Proofs.OpenCondition
import Canon.TangleGeneral.Higher.Proofs.Classes.Open
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberFamily
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberMiddle
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchMember

/-!
# Members which are old, or patched between the centres of their outer intervals

Whether a marked member is old or has an aligned Morse patch on the box between the centres of its
outer intervals depends on the member and its values alone, so it is a condition on members for
smoothing.  A new point is horizontal, so it lies between these centres.

## Main definitions

* `TangleGeneral.Higher.IsOldOrCentred G₀ j μ vals`: old, or patched between the centres.

## Main results

* `TangleGeneral.Higher.isOldOrCentred_iff`: in terms of the new points.
* `TangleGeneral.Higher.mem_centredBox_of_new`: new points lie between the centres.
-/

open Set Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsHorizontalIn)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}

/-- **Old, or patched between the centres:** all values meet the older condition, or there is an
aligned Morse patch on the box between the centres of the outer intervals. -/
def IsOldOrCentred (G₀ : MarkCondition k (n + 1) V) (j : ℕ)
    (μ : FamilyMember (k + (n + 1)) 1 K)
    (vals : Canon.Bordism.Ambient (k + (n + 1)) → Option V) : Prop :=
  (∀ e ∈ μ.part 0, ∀ x, vals e = some x → G₀.Good μ.union e x) ∨
    HasMorsePatchOn j (timesOfMember μ) (centredBox μ.lo μ.hi)

/-- In terms of the new points. -/
theorem isOldOrCentred_iff {G₀ : MarkCondition k (n + 1) V}
    {μ : TangMember (markProj π V) K} :
    IsOldOrCentred G₀ j μ.base (markValue μ) ↔
      (∀ e ∈ μ.base.part 0, ¬ IsNewPointIn G₀ μ e) ∨
        HasMorsePatchOn j (timesOfMember μ.base) (centredBox μ.base.lo μ.base.hi) := by
  refine or_congr_left (forall₂_congr fun e _ ↦ ⟨fun h ⟨z, hz, hbad⟩ ↦ hbad (h _ ?_),
    fun h x hx ↦ ?_⟩)
  · simp [markValue, hz]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact by_contra fun hbad ↦ h ⟨z, hz, hbad⟩

variable {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π (Mark k n)) K}
  (hv : IsTangFamily v) {s : P} {e : Canon.Bordism.Ambient (k + (n + 1))}
  (he : e ∈ (v s).base.part 0) (hnew : IsNewPointIn (filtrationCondition k n j) (v s) e)
include hv he hnew

/-- A new point is horizontal: elsewhere no chart has a critical height. -/
theorem isHorizontalIn_of_new : IsHorizontalIn (k := k + n) (v s).base e := by
  obtain ⟨z, -, hbad⟩ := hnew
  have hpart : (v s).base.union = (v s).base.part 0 :=
    iUnion_eq_const fun β : Fin 1 ↦ by rw [Subsingleton.elim β 0]
  rw [hpart] at hbad
  change ¬ HasFrameData (CriticalData.IsInFiltration j) _ _ _ at hbad
  simp only [HasFrameData, FramedFunctions.HasDataAt, not_forall] at hbad
  obtain ⟨f, hf, c₀, hc, hcrit, -⟩ := hbad
  have h0 : ∀ q, ∀ y ∈ (v q).base.part 0, y.1 = 0 := fun q y hy ↦
    hv.fst_eq_zero q y (mem_iUnion.2 ⟨0, hy⟩)
  obtain ⟨c, hcs, hce, hci, hcm, hfun⟩ := exists_timesParam (h0 s) hf hc
  refine (isHorizontalIn_iff_fderiv (k := k + n) hv.isMemberFamily h0 he hcs hce hci hcm).2 ?_
  exact (congrArg (fderiv ℝ · 0) (hfun (Fin.last n))).trans hcrit

/-- It lies between the centres of the outer intervals. -/
theorem mem_centredBox_of_new : e.2 ∈ centredBox (v s).base.lo (v s).base.hi := fun i _ ↦ by
  have h := Generation.IsHorizontalIn.mem_Ioo hv.isMemberFamily
    (isHorizontalIn_of_new hv he hnew) i
  have hl := Generation.lo_lt_hi_member (k := k + n) hv.isMemberFamily s i
  exact ⟨by linarith [h.1, (hl 0).1], by linarith [h.2, (hl (Fin.last _)).1]⟩

end TangleGeneral.Higher
