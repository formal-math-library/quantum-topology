import Canon.TangleGeneral.FramedFunctions.Proofs.MarkExport
import Canon.TangleGeneral.Higher.Proofs.Cap.Attached
import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint

/-!
# Generators of every dimension on marked tangles

The marked tangles with the filtration by the index, the continuous families of the top step and
the completed families give generators of the tangles of every positive dimension, as soon as the
caps are attached at the first step.

## Main definitions

* `TangleGeneral.Higher.markedPart k n j`: the steps of the filtration by the index.
* `TangleGeneral.Higher.framedTangles k n`: framed tangles with the zero label and the trivial
  change of frames.
* `TangleGeneral.Higher.completedPoint k n`: the empty tangles with the framed point attached,
  completed.
* `TangleGeneral.Higher.markedGenerators`: the generators from the attachment of the caps.

## Main results

* `TangleGeneral.Higher.completedPoint_completionMarks`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle Canon.Bordism
open CobordismGeneral
open CobordismGeneral.FramedFunctions (IsCompletedData PairLabel)
open TangleGeneral.Local (Diagram Sub IsLocal)
open TangleGeneral.Generation (IsAttached cellWith cellBoundaryWith cellBoundaryWithι)
open TangleGeneral.Continuous
open TangleGeneral.FramedFunctions
open TangleGeneral.Labels (PathSpace LabelledSimplex pathStart labelModel baseMap mapPointModel
  pathMap ofTang)
open scoped Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The steps of the filtration by the index** of the marked tangles. -/
abbrev markedPart (k n j : ℕ) : Sub (markedTangles (baseMap 0 k (n + 1)) (Mark k n)) :=
  markedSub (filtrationCondition k n j) (baseMap 0 k (n + 1))

/-- The steps increase. -/
theorem monotone_markedPart : Monotone (markedPart k n) :=
  monotone_nat_of_le_succ fun _ ↦ markedSub_mono filtrationCondition_mono

/-- The zero covectors with the standard inner product and zero weights. -/
def zeroMark (k n : ℕ) : Mark k n :=
  (0, ⟨1, Matrix.PosDef.one⟩, 0)

/-- Framed tangles with the zero label and the trivial change of frames. -/
def framedTangles (k n : ℕ) : Tang 0 k (n + 1) ⟶ frameModel k n (PairLabel n) :=
  tangToDiagram k (n + 1) ≫
    mapPointModel (π := frameLabelPlane k n (PairLabel n))
      (ContinuousMap.const PUnit (0, FrameChange.refl (n + 1))) fun _ ↦ rfl

/-- Forgetting the labels gives the framed tangles. -/
theorem framedTangles_forgetFrames (k n : ℕ) :
    framedTangles k n ≫ forgetFrames k n (PairLabel n) = tangToDiagram k (n + 1) :=
  NatTrans.ext <| funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun v ↦ by
    refine Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun p ↦ ?_))
    refine (Option.map_map _ _ _).trans ?_
    exact congrFun Option.map_id _

/-- The frame of a path is orthonormal. -/
theorem coordMatrix_pathFrame_orthonormal (γ : PlanePath k (n + 1)) :
    (coordMatrix k (pathFrame γ))ᵀ * coordMatrix k (pathFrame γ) = 1 := by
  have hc : ∀ i x, coordMatrix k (pathFrame γ) x i = liftedFrame γ i (Sum.inr x) := fun i x ↦ by
    show ((prependTimesEquiv k (n + 1)).symm
      (prependTimesEquiv k (n + 1) (ofEuclid (k + (n + 1)) (liftedFrame γ i)))).2 x = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ← toEuclid_apply_inr, toEuclid_ofEuclid]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← orthonormal_iff_ite.1 (orthonormal_liftedFrame (γ := γ)) i j, real_inner_comm]
  simp [hc, PiLp.inner_apply, Fintype.sum_sum_type]

/-- The trivial change keeps a frame. -/
theorem combineFrame_refl (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    combineFrame v ((FrameChange.refl (n + 1)).1 0) = v := by
  funext i
  simp [combineFrame, FrameChange.refl, Pi.single_apply]

/-- The mark of the zero label with the trivial change is the zero mark. -/
theorem frameMark_zero (z : PathSpace (frameLabelPlane k n (PairLabel n)))
    (hz : z.1.1 = (0, FrameChange.refl (n + 1))) : frameMark z = zeroMark k n := by
  have hv : readFrameLabel z = (pathFrame z.1.2, 0) := by
    rw [readFrameLabel, hz, combineFrame_refl]
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · funext a
    show (z.1.1.1.2 a) ᵥ* _ = 0
    rw [hz]
    exact Matrix.zero_vecMul _
  · show frameMetric (coordMatrix k (readFrameLabel z).1) = 1
    rw [hv]
    exact frameMetric_of_orthonormal (coordMatrix_pathFrame_orthonormal _)

/-- The members of labelled simplices with moved points are the members with moved labels. -/
theorem simplexMembers_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(X, Plane k n)} {π' : C(Y, Plane k n)} (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y)
    {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((Labels.Labelled (r := 0) (pathStart π')).obj d).obj l) (s : ExtSimplex l.unop.len) :
    simplexMembers (((Labels.Labelled.map (pathMap (π := π') (π' := π) f hf) fun _ ↦ rfl).app d).app
      l σ) s = Labels.mapPoint f hf (simplexMembers σ s) := by
  refine TangMember.ext rfl (funext fun e ↦ ?_)
  let σ' : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (d.unop i).len) l.unop.len :=
    ((Labels.Labelled.map (pathMap (π := π') (π' := π) f hf) fun _ ↦ rfl).app d).app l σ
  show (simplexMembers σ' s).label e = ((simplexMembers σ s).label e).map _
  by_cases he : e ∈ (simplexMembers σ s).base.union
  · rw [label_simplexMembers_of_mem σ' he, label_simplexMembers_of_mem σ he]
    rfl
  · rw [label_simplexMembers_of_notMem σ' he, label_simplexMembers_of_notMem σ he]
    rfl

/-- Marking framed tangles with the zero label gives them the zero mark. -/
theorem markMember_framedTangles {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (σ : ((Tang 0 k (n + 1)).obj d).obj l)
    (s : Canon.TopologicalSimplex l.unop.len) :
    markMember ((((framedTangles k n).app d).app l σ).1 s) =
      simplexMembers (((constMark k (n + 1) (zeroMark k n)).app d).app l σ) (stdToExt s) := by
  refine Eq.trans ?_ (simplexMembers_map
    ((ContinuousMap.id PUnit).prodMk (ContinuousMap.const PUnit (zeroMark k n))) (fun _ ↦ rfl)
    (((ofTang 0 k (n + 1)).app d).app l σ) (stdToExt s)).symm
  refine TangMember.ext rfl (funext fun e ↦ ?_)
  refine (Option.map_map _ _ _).trans (congrArg (Option.map · _) (funext fun z ↦ ?_))
  exact Subtype.ext (Prod.ext (Prod.ext rfl (frameMark_zero _ rfl)) rfl)

/-- The empty tangles and the point among the marked tangles are their images with the mark. -/
theorem regularAttachedPoint_ι (v : Mark k n) :
    regularAttachedPoint k n v ≫ (markedPart k n 0).ι =
      pushout.desc (Tang.empty 0 k (n + 1)) (representable.desc (Tang.point 0 k (n + 1)))
        (Tang.cellBoundary_point 0 k (n + 1)).symm ≫ constMark k (n + 1) v := by
  refine pushout.hom_ext ?_ ?_
  · rw [regularAttachedPoint, pushout.inl_desc_assoc, pushout.inl_desc_assoc]
    rfl
  · rw [regularAttachedPoint, pushout.inr_desc_assoc, pushout.inr_desc_assoc]
    rfl

/-- The empty tangles and the point among the marked tangles, element by element. -/
theorem regularAttachedPoint_apply (v : Mark k n) {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (a : ((pushout (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
        representable.desc (Tang.pointIntervals k (n + 1)))
      (representableBoundaryι (cellIndex (k + (n + 1)) k))).obj d).obj l) :
    (((regularAttachedPoint k n v).app d).app l a).1 = ((constMark k (n + 1) v).app d).app l
      (((pushout.desc (Tang.empty 0 k (n + 1)) (representable.desc (Tang.point 0 k (n + 1)))
        (Tang.cellBoundary_point 0 k (n + 1)).symm).app d).app l a) :=
  by
  have h := NatTrans.congr_app (NatTrans.congr_app (regularAttachedPoint_ι v) d) l
  exact ConcreteCategory.congr_hom h a

/-- Marks which allow no critical point come from labels with all data allowed. -/
theorem isGoodMember_of_markMember (Q : CriticalData (n + 1) (PairLabel n) → Prop)
    {K : Fin (k + (n + 1)) → ℕ} {P : Type} [TopologicalSpace P]
    {v : P → TangMember (frameLabelPlane k n (PairLabel n)) K} (hv : IsTangFamily v) (s : P)
    (h : IsMarkedAt (filtrationCondition k n 0) (markMember (v s))) :
    IsGoodMember (HasFrameDataAt Q) (v s) := by
  intro p hp z hz c hc hcrit
  obtain ⟨w, -, hw⟩ := hv.exists_label
  have hl := hw ⟨(p, s), hp⟩
  obtain rfl : z = w ⟨(p, s), hp⟩ := Option.some_injective _ (hz.symm.trans hl.1)
  have hf := isFrameIn_readFrameLabel
    ⟨hl.2, fun _ hu ↦
      fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero s) hu⟩
  have hg := h p (markLabel (w ⟨(p, s), hp⟩)) (congrArg (Option.map markLabel) hz)
  have ho : IsOrthoFrame (frameMark (w ⟨(p, s), hp⟩)).2.1 (readFrameLabel (w ⟨(p, s), hp⟩)).1 :=
    ⟨hf.2, fun i j ↦ by
      have key := congrFun (congrFun (frameMetric_orthonormal (injective_coordMatrix hf)) i) j
      rw [Matrix.one_apply, Matrix.mul_assoc, Matrix.mul_apply'] at key
      exact key⟩
  exact CriticalData.not_isInFiltration_zero _ (hg _ ho c hc hcrit) |>.elim

/-- Framed tangles whose zero marks allow no critical point have all data allowed with the zero
label. -/
theorem mem_dataSub_framedTangles (Q : CriticalData (n + 1) (PairLabel n) → Prop)
    {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((Tang 0 k (n + 1)).obj d).obj l)
    (h : (markedPart k n 0).Mem (((constMark k (n + 1) (zeroMark k n)).app d).app l σ)) :
    (dataSub k Q).Mem (((framedTangles k n).app d).app l σ) := fun s ↦
  isGoodMember_of_markMember Q (((framedTangles k n).app d).app l σ).2 s
    (markMember_framedTangles σ s ▸ h (stdToExt s))

/-- **The empty tangles with the framed point attached, completed.** -/
def completedPoint (k n : ℕ) :
    pushout (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
        representable.desc (Tang.pointIntervals k (n + 1)))
      (representableBoundaryι (cellIndex (k + (n + 1)) k)) ⟶
      (dataSub k (IsCompletedData (n := n))).toDiagram :=
  Sub.lift (pushout.desc (Tang.empty 0 k (n + 1)) (representable.desc (Tang.point 0 k (n + 1)))
      (Tang.cellBoundary_point 0 k (n + 1)).symm ≫ framedTangles k n) _
    fun a ↦ mem_dataSub_framedTangles _ _
      ((regularAttachedPoint_apply (zeroMark k n) a) ▸
        (((regularAttachedPoint k n (zeroMark k n)).app _).app _ a).2)

/-- It lies over the empty tangles with the framed point attached. -/
theorem completedPoint_ι (k n : ℕ) : completedPoint k n ≫ (dataSub k IsCompletedData).ι =
    pushout.desc (Tang.empty 0 k (n + 1)) (representable.desc (Tang.point 0 k (n + 1)))
      (Tang.cellBoundary_point 0 k (n + 1)).symm ≫ framedTangles k n :=
  rfl

/-- **They are completed as they stand.** -/
theorem completedPoint_completionMarks (k n : ℕ) :
    completedPoint k n ≫ completionMarks k n =
      regularAttachedPoint k n (zeroMark k n) ≫
        Sub.homOfLE (monotone_markedPart (Nat.zero_le (n + 2))) ≫
          toMarkedDiagram (filtrationCondition k n (n + 2)) (baseMap 0 k (n + 1)) :=
  NatTrans.ext <| funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine Subtype.ext (funext fun s ↦ ?_)
    refine (markMember_framedTangles _ s).trans ?_
    exact congrArg (simplexMembers · (stdToExt s))
      (regularAttachedPoint_apply (zeroMark k n) a).symm

/-- **Generators of dimension `n + 1` on the marked tangles**, once the caps are attached at the
first step of the filtration by the index. -/
def markedGenerators {S : SSet.{0}} {b : cellBoundaryWith (k + n) S ⟶ (markedPart k n 0).toDiagram}
    {c : cellWith (k + n) S ⟶ (markedPart k n 1).toDiagram}
    (h : IsAttached (cellBoundaryWithι (k + n) S) b c
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1)))) : Generators k (n + 1) :=
  capGenerators monotone_markedPart (top := n + 2) (Nat.le_add_left 2 n)
    (tangToDiagram k (n + 1))
    (Local.isLocal_of_levelwise fun K ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_tangToDiagram K))
    (toMarkedDiagram (filtrationCondition k n (n + 2)) (baseMap 0 k (n + 1)))
    (isLocal_toMarkedDiagram (isOpenCondition_filtrationCondition k n (n + 2)))
    (forgetMarksModel (filtrationCondition k n (n + 2)) (baseMap 0 k (n + 1)))
    (completionMarks k n) (isLocal_completionMarks_forget k n)
    (regularAttachedPoint k n (zeroMark k n))
    (by
      rw [← Category.assoc, ← Category.assoc, Category.assoc (regularAttachedPoint k n _),
        ← completedPoint_completionMarks, Category.assoc,
        completionMarks_forgetMarksModel, ← Category.assoc, completedPoint_ι,
        Category.assoc, framedTangles_forgetFrames])
    (completedPoint k n) (completedPoint_completionMarks k n) h

end TangleGeneral.Higher
