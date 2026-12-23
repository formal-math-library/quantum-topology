import Canon.TangleGeneral.FramedFunctions.Proofs.CompletedTransfer
import Canon.TangleGeneral.FramedFunctions.Proofs.FrameExport
import Canon.TangleGeneral.FramedFunctions.Proofs.Tracked
import Canon.TangleGeneral.Higher.Proofs.Classes.Frames
import Canon.TangleGeneral.Higher.Proofs.Models

/-!
# Completed tangles as marked tangles of framed functions

In every dimension a label with completed data gives a mark: the covectors of its list and the
inner product in which its frame is orthonormal.  At every point these marks are those of framed
functions, so completed tangles map to the continuous families of marked tangles in the top step
of the filtration by the index, and forgetting the marks, the composite into all tangles is seen
as an equivalence by every target.

## Main definitions

* `TangleGeneral.FramedFunctions.frameMark z`: the mark of a label.
* `TangleGeneral.FramedFunctions.completionMarks k n`: completed tangles in the marked framed
  functions.
* `TangleGeneral.Continuous.forgetMarksModel G π`: forgetting marks of continuous families.

## Main results

* `TangleGeneral.FramedFunctions.isLocal_completionMarks_forget`
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.FramedFunctions (IsCompletedData PairLabel)
open TangleGeneral.Continuous
open TangleGeneral.Higher (Mark frameModel dataSub filtrationCondition
  isWeakEquivalence_dataSub_ι mem_tangentConeAt_of_isFrameChart)
open TangleGeneral.Labels (PathSpace labelModel baseMap regridLabels mapPointModel pathMap)
open TangleGeneral.Excision (timesInside)
open CobordismLow (totalSet)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  (G : MarkCondition k n V) (π : C(X, Plane k n))

/-- The families of marked members among all labelled families. -/
def markedCutModelι : (markedCutModel G π).diagram ⟶ (labelModel (markProj π V)).diagram where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨v.1, v.2.1⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- **Forgetting the marks** of continuous families. -/
def forgetMarksModel : (markedCutModel G π).diagram ⟶ (labelModel π).diagram :=
  markedCutModelι G π ≫ mapPointModel ContinuousMap.fst fun _ ↦ rfl

end TangleGeneral.Continuous

namespace TangleGeneral.FramedFunctions

variable {k n : ℕ}

/-- The mark of a label: the covectors of its list, the inner product of its frame, no weights. -/
def frameMark (z : PathSpace (frameLabelPlane k n (PairLabel n))) : Mark k n :=
  (markCovectors k (readFrameLabel z).1 z.1.1.1.2,
    ⟨frameMetric (coordMatrix k (readFrameLabel z).1), posDef_frameMetric _⟩, 0)

/-- A label with its mark. -/
def markLabel (z : PathSpace (frameLabelPlane k n (PairLabel n))) :
    PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n)) :=
  ⟨((PUnit.unit, frameMark z), z.1.2), z.2⟩

/-- The frame of an admissible label is a frame in space. -/
theorem isFrameIn_readFrameLabel {L : Type} [TopologicalSpace L]
    {W : Submodule ℝ (Canon.Bordism.Ambient (k + (n + 1)))}
    {z : PathSpace (frameLabelPlane k n L)} (hz : IsAdmissibleLabel W z) :
    IsFrameIn k (readFrameLabel z).1 :=
  ⟨(isAdmissible_readFrameLabel hz).1, fun i j hj ↦ by
    simp [readFrameLabel, combineFrame, Prod.fst_sum, Finset.sum_apply,
      pathFrame_fst_eq_zero _ _ hj]⟩

/-- **The marks of completed data are those of framed functions.** -/
theorem hasFrameData_frameMark {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))}
    {z : PathSpace (frameLabelPlane k n (PairLabel n))}
    (hz : IsAdmissibleLabel (Submodule.span ℝ (tangentConeAt ℝ U e)) z)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ U e)) = n + 1)
    (h : HasFrameDataAt IsCompletedData U e z) :
    (filtrationCondition k n (n + 2)).Good U e (frameMark z) := by
  intro f hf c hc hcrit
  refine hasDataAt_isInFiltration_of_isCompletedData (isFrameIn_readFrameLabel hz) h (fun i ↦ ?_)
    (fun i j ↦ hf.weightedDot_eq i j) c hc hcrit
  let P := prependTimesEquiv k (n + 1)
  have hi : P.symm (f i) ∈ tangentConeAt ℝ U e := by
    have h := mem_tangentConeAt_of_isFrameChart hc i
    rw [show (⇑(prependTimesEquiv k (n + 1)) : _ → Canon.Bordism.Ambient (n + 1)) =
      P.toContinuousLinearMap from rfl, tangentConeAt_image P.toContinuousLinearMap
        P.symm.toContinuousLinearMap fun x ↦ P.symm_apply_apply x] at h
    obtain ⟨u, hu, hu'⟩ := h
    rw [← show P u = f i from hu', P.symm_apply_apply]
    exact hu
  rw [span_eq_of_isAdmissible (isAdmissible_readFrameLabel hz)
    ((P.toLinearEquiv.finrank_map_eq _).trans hrank)]
  exact ⟨_, Submodule.subset_span hi, P.apply_symm_apply (f i)⟩

/-- A member with its labels marked. -/
def markMember {K : Fin (k + (n + 1)) → ℕ}
    (μ : TangMember (frameLabelPlane k n (PairLabel n)) K) :
    TangMember (markProj (baseMap 0 k (n + 1)) (Mark k n)) K :=
  ⟨μ.base, fun e ↦ (μ.label e).map markLabel⟩

/-- Marking keeps families. -/
theorem isTangFamily_markMember {K : Fin (k + (n + 1)) → ℕ} {P : Type} [TopologicalSpace P]
    {v : P → TangMember (frameLabelPlane k n (PairLabel n)) K} (hv : IsTangFamily v) :
    IsTangFamily fun s ↦ markMember (v s) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  have hadm : ∀ p, IsFrameIn k (readFrameLabel (w p)).1 := fun p ↦
    isFrameIn_readFrameLabel
      ⟨(hwv p).2, fun _ hu ↦ fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero _) hu⟩
  have hf : Continuous fun p ↦ (readFrameLabel (w p)).1 :=
    continuous_fst.comp (continuous_readFrameLabel.comp hw)
  have hm : Continuous fun p ↦ frameMark (w p) :=
    (continuous_markCovectors hf hadm (continuous_snd.comp (continuous_fst.comp
      (continuous_fst.comp (continuous_subtype_val.comp hw))))).prodMk
      (((continuous_frameMetric_coordMatrix hf hadm).subtype_mk _).prodMk continuous_const)
  exact ⟨hv.isMemberFamily, hv.fst_eq_zero,
    fun s e he ↦ congrArg (Option.map _) (hv.label_eq_none s e he),
    ⟨fun p ↦ markLabel (w p), (((continuous_const (y := PUnit.unit)).prodMk hm).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hw))).subtype_mk _,
      fun p ↦ ⟨congrArg (Option.map _) (hwv p).1, (hwv p).2⟩⟩⟩

/-- Marking commutes with new boxes. -/
theorem markMember_regridLabels {K K' : Fin (k + (n + 1)) → ℕ}
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
    (μ : TangMember (frameLabelPlane k n (PairLabel n)) K) :
    markMember (regridLabels lo hi μ) = regridLabels lo hi (markMember μ) := by
  refine TangMember.ext rfl (funext fun e ↦ ?_)
  by_cases he : e ∈ timesInside lo hi
  · change ((regridLabels lo hi μ).label e).map markLabel = _
    rw [Labels.label_regridLabels_of_mem μ he, Labels.label_regridLabels_of_mem _ he]
    rfl
  · change ((regridLabels lo hi μ).label e).map markLabel = _
    rw [Labels.label_regridLabels_of_notMem μ he, Labels.label_regridLabels_of_notMem _ he]
    rfl

/-- Completed members are marked members of framed functions. -/
theorem isMarkedAt_markMember {K : Fin (k + (n + 1)) → ℕ} {b : SimplexCategory}
    {v : Canon.TopologicalSimplex b.len → TangMember (frameLabelPlane k n (PairLabel n)) K}
    (hv : IsTangFamily v) (s : Canon.TopologicalSimplex b.len)
    (h : IsGoodMember (HasFrameDataAt IsCompletedData) (v s)) :
    IsMarkedAt (filtrationCondition k n (n + 2)) (markMember (v s)) := by
  intro e y hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  have he := hv.mem_union hz
  obtain ⟨w, -, hw⟩ := hv.exists_label
  have hp := hw ⟨(e, s), he⟩
  obtain rfl : z = w ⟨(e, s), he⟩ := Option.some_injective _ (hz.symm.trans hp.1)
  exact hasFrameData_frameMark
    ⟨hp.2, fun _ hu ↦ fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero _) hu⟩
    (finrank_span_tangentConeAt hv.isMemberFamily ⟨(e, s), he⟩) (h e he _ hz)

/-- **Completed tangles in the marked framed functions.** -/
def completionMarks (k n : ℕ) : (dataSub k (IsCompletedData (n := n))).toDiagram ⟶
    (markedCutModel (filtrationCondition k n (n + 2)) (baseMap 0 k (n + 1))).diagram where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ markMember (v.1.1 s), isTangFamily_markMember v.1.2,
        fun s ↦ isMarkedAt_markMember v.1.2 s (v.2 s)⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (funext fun s ↦ markMember_regridLabels _ _ (v.1.1 s))

/-- Forgetting the marks of completed tangles forgets their frames and labels. -/
theorem completionMarks_forgetMarksModel (k n : ℕ) : completionMarks k n ≫
    forgetMarksModel (filtrationCondition k n (n + 2)) (baseMap 0 k (n + 1)) =
      (dataSub k IsCompletedData).ι ≫ forgetFrames k n (PairLabel n) :=
  NatTrans.ext <| funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun v ↦ by
    refine Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun p ↦ ?_))
    exact Option.map_map _ _ _

/-- **The export of completed tangles**: through the marked framed functions, into all tangles,
they are seen as an equivalence by every target. -/
theorem isLocal_completionMarks_forget (k n : ℕ) :
    Local.IsLocal (completionMarks k n ≫
      forgetMarksModel (filtrationCondition k n (n + 2)) (baseMap 0 k (n + 1))) := by
  rw [completionMarks_forgetMarksModel]
  exact (Local.isLocal_of_levelwise
    (isWeakEquivalence_dataSub_ι (hasTrackedDeformations_isCompletedData k n))).comp
      isLocal_forgetFrames

end TangleGeneral.FramedFunctions
