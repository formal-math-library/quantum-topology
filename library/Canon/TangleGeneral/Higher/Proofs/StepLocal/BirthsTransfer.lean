import Canon.TangleGeneral.Continuous.Proofs.Marked.OpenModel
import Canon.TangleGeneral.Higher.Proofs.Models.OpenTransfer
import Canon.TangleGeneral.Higher.Proofs.StepLocal.BirthFormNear
import Canon.TangleGeneral.Higher.Proofs.StepLocal.BirthNearOpen
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MiddleOne

/-!
# The class of a step of births is local

In an open class of marks within the middle or the data of a step of births, small boxes around
each point of a member are in the middle with at most one new point or have the form of a birth.
So the continuous families all whose members are in the middle with at most one new point and
those all whose members have the form near the centred box include together locally in all, and
smooth families of formed members, and of formed middle ones, model the continuous ones.  So do the
marked tangles, these properties being open: the middle of the step and the formed tangles include
locally in all tangles of the class.

## Main definitions

* `TangleGeneral.Higher.middleOrFormed p Q`: the two properties.

## Main results

* `TangleGeneral.Higher.isLocal_middleOne_union_hasBirthForm`: the locality of families.
* `TangleGeneral.Higher.isOpenMemberCondition_isMiddleOne_and_hasBirthFormNear`: both at once.
* `TangleGeneral.Higher.mem_robustUnion_middleOrFormedSub_iff`: the robust families.
* `TangleGeneral.Higher.isLocal_birthStepSub_le`: **the class of a step of births is local.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Excision.CutModel (isHereditary_iUnion_memberSub)
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)} (p : Fin (n + 1))
  (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)

/-- In the middle with at most one new point, and the form of a birth. -/
def middleOrFormed (b : Bool) {K : Fin (k + (n + 1)) → ℕ}
    (μ : (markedCutModel G π).Member K) : Prop :=
  bif b then HasBirthForm p Q μ else IsMiddleOne ((p : ℕ) + 1) μ.base (markValue μ)

/-- New intervals keep both. -/
theorem middleOrFormed_regrid (b : Bool) {K K' : Fin (k + (n + 1)) → ℕ}
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : (markedCutModel G π).Member K)
    (h : middleOrFormed p Q b μ) :
    middleOrFormed p Q b ((markedCutModel G π).regrid lo hi μ) := by
  cases b
  · exact isMiddleOne_regrid lo hi μ h
  · exact HasBirthForm.regrid h lo hi

variable (π G) in
/-- **The families of middle members with at most one new point and those of members with the
form.** -/
abbrev middleOrFormedSub : Sub (markedCutModel G π).diagram :=
  Sub.iUnion fun b ↦ (markedCutModel G π).memberSub
    (fun μ ↦ middleOrFormed p Q b μ) (fun lo hi μ h ↦ middleOrFormed_regrid p Q b lo hi μ h)

variable (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) {Q}
  (hQ : IsOpenCondition Q)
include hπ hQ

/-- Both have box margins. -/
theorem hasBoxMargin_middleOrFormed (b : Bool) :
    (markedCutModel G π).HasBoxMargin fun μ ↦ middleOrFormed p Q b μ := by
  cases b
  · exact hasBoxMargin_isMiddleOne
  · exact hasBoxMargin_hasBirthForm hπ hQ

/-- **The robust families**: all members in the middle with at most one new point, or all with
the form of a birth near the centred box. -/
theorem mem_robustUnion_middleOrFormedSub_iff {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {l : ℕ} (v : ((markedCutModel G π).diagram.obj d) _⦋l⦌) :
    ((markedCutModel G π).trimming.robustUnion (middleOrFormedSub π G p Q)).Mem v ↔
      (∀ s, IsMiddleOne ((p : ℕ) + 1) (v.1 s).base (markValue (v.1 s))) ∨
        ∀ s, HasBirthFormNear p Q (v.1 s) := by
  have hv := isFamily_markedCutModel_iff.1 v.2
  refine (Excision.CutModel.mem_robustUnion_iUnion_memberSub_iff
      (fun b _ _ lo hi μ h ↦ middleOrFormed_regrid p Q b lo hi μ h)
      (fun b ↦ hasBoxMargin_middleOrFormed p hπ hQ b)).trans
    (Bool.exists_bool.trans (or_congr (forall_congr' fun s ↦ ⟨fun ⟨c, hc, h⟩ ↦
      (isMiddleOne_trimMember_iff hv s hc).1 h, fun h ↦ ⟨1, ⟨one_pos, le_rfl⟩,
        (isMiddleOne_trimMember_iff hv s ⟨one_pos, le_rfl⟩).2 h⟩⟩)
      (forall_congr' fun s ↦ (and_iff_right ?_).symm)))
  obtain ⟨F, hF⟩ := hv.isTangFamily.isMemberFamily
  rw [← congrFun hF s]
  exact ⟨fun i j ↦ F.grid.lo_lt_hi i j s, fun i ↦ F.grid.monotone_lo i s,
    fun i ↦ F.grid.monotone_hi i s⟩

/-- Middle members with the form are an open condition. -/
theorem isOpenMemberCondition_isMiddleOne_and_hasBirthFormNear
    (G : MarkCondition k (n + 1) (Mark k n)) {K : Fin (k + (n + 1)) → ℕ} :
    IsOpenMemberCondition (K := K) G π fun b u ↦
      IsMiddleOne ((p : ℕ) + 1) b u ∧ HasBirthFormNearOn π p Q b u :=
  fun hv ↦ (isOpenMemberCondition_isMiddleOne (j := (p : ℕ) + 1) hv).inter
    (isOpenMemberCondition_hasBirthFormNear (p := p) hπ hQ G hv)

variable (hG : G.IsOpenCondition)
  (hslope : ∀ J, Q J → (slopeData 1 J).IsAllowed (p + 1) ∧
    ((slopeData 1 J).IsBirth p → (slopeData 1 J).IsFoldSlope p))
  (hgood : ∀ U e w, G.Good U e w → ∀ f, IsOrthoFrame w.2.1 f → FramedFunctions.HasDataAt
    (fun J ↦ (slopeData 1 J).IsBeforeBirths (p + 1) ∨ Q J)
    (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) (f, slopeLabels w f))
include hG hslope hgood

/-- **Middle members with at most one new point and forms of births are local.** -/
theorem isLocal_middleOne_union_hasBirthForm : IsLocal (middleOrFormedSub π G p Q).ι := by
  refine isLocal_iUnion_memberSub_markedCutModel hG
    (fun b _ _ lo hi μ h ↦ middleOrFormed_regrid p Q b lo hi μ h)
    (fun b ↦ hasBoxMargin_middleOrFormed p hπ hQ b) (a₀ := false)
    (fun {K} μ hμ e he ↦ absurd (hμ ▸ he : e ∈ (∅ : Set _)) (Set.notMem_empty e))
    fun {d} v e he ↦ ?_
  set x : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  by_cases hmid : ∀ z, (v.1 x).label e = some z →
      (middleCondition k n ((p : ℕ) + 1)).Good (v.1 x).base.union e z.1.1.2
  · obtain ⟨O, hO, h⟩ := exists_nhds_isMiddleOne_regrid v he hmid
    exact ⟨false, O, hO, fun lo hi hsub ↦ h lo hi hsub⟩
  · push Not at hmid
    obtain ⟨z, hz, hbad⟩ := hmid
    obtain ⟨O, hO, h⟩ := exists_nhds_hasBirthForm_regrid hπ (isFamily_markedCutModel_iff.1 v.2)
      hz hQ (hgood _ _ _ (v.2.2 x e z hz)) hslope hbad
    exact ⟨true, O, hO, fun lo hi hsub ↦ h lo hi hsub⟩

/-- **The class of a step of births is local.**  In an open class with the earlier data and
within the middle or the data of the step, the middle and the formed tangles include locally in
all. -/
theorem isLocal_birthStepSub_le
    (hG₀ : ∀ {U e w}, (filtrationCondition k n ((p : ℕ) + 1)).Good U e w → G.Good U e w) :
    IsLocal (Sub.homOfLE (birthStepSub_le (p := p) (Q := Q) (le_refl (markedSub G π))
      (middleOneSub_le (j := (p : ℕ) + 1) hG₀))) := by
  have hformed : ∀ K, Canon.IsWeakEquivalence
      (restrictPointwise (markedModel G hG π K) fun μ ↦ HasBirthFormNear p Q μ) := fun K ↦ by
    have e : (fun μ : TangMember (markProj π (Mark k n)) K ↦
        HasBirthFormNearOn π p Q μ.base (markValue μ)) = fun μ ↦ HasBirthFormNear p Q μ :=
      funext fun μ ↦ propext hasBirthFormNearOn_iff
    exact e ▸ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition hG
      (isOpenMemberCondition_hasBirthFormNear hπ hQ G)
  have hboth : ∀ K, Canon.IsWeakEquivalence (restrictPointwise (markedModel G hG π K) fun μ ↦
      IsMiddleOne ((p : ℕ) + 1) μ.base (markValue μ) ∧ HasBirthFormNear p Q μ) := fun K ↦ by
    have e : (fun μ : TangMember (markProj π (Mark k n)) K ↦
        IsMiddleOne ((p : ℕ) + 1) μ.base (markValue μ) ∧
          HasBirthFormNearOn π p Q μ.base (markValue μ)) =
      fun μ ↦ IsMiddleOne ((p : ℕ) + 1) μ.base (markValue μ) ∧ HasBirthFormNear p Q μ :=
      funext fun μ ↦ propext (and_congr_right' hasBirthFormNearOn_iff)
    exact e ▸ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition hG
      (Q := fun b u ↦ IsMiddleOne ((p : ℕ) + 1) b u ∧ HasBirthFormNearOn π p Q b u)
      fun hv ↦ isOpenMemberCondition_isMiddleOne_and_hasBirthFormNear p hπ hQ G hv
  refine isLocal_homOfLE_markedSub_of_two hG
    (fun K μ ↦ IsMiddleOne ((p : ℕ) + 1) μ.base (markValue μ))
    (fun K μ ↦ HasBirthFormNear p Q μ)
    (birthStepSub_le (p := p) (Q := Q) (le_refl (markedSub G π))
      (middleOneSub_le (j := (p : ℕ) + 1) hG₀))
    (Y := (markedCutModel G π).trimming.robustUnion (middleOrFormedSub π G p Q))
    (fun {K L} σ hσ ↦ ?_) (fun v ↦ mem_robustUnion_middleOrFormedSub_iff p hπ hQ v)
    (fun _ ↦ isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition hG
      isOpenMemberCondition_isMiddleOne) hformed hboth
    (Excision.CutModel.isLocal_robustUnion_ι_of_isHereditary
      (isHereditary_iUnion_memberSub fun b _ _ lo hi μ h ↦ middleOrFormed_regrid p Q b lo hi μ h)
      (isLocal_middleOne_union_hasBirthForm p hπ hQ hG hslope hgood))
  refine Iff.trans ?_ Or.comm
  exact or_congr (and_iff_left hσ) (mem_middleOneSub_iff hσ)

end TangleGeneral.Higher
