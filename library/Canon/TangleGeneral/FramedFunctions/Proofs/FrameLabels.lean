import Canon.Lemmas.CobordismGeneral.Sites.FrameCoords
import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.TangleGeneral.FramedFunctions.Proofs.FramePlane
import Canon.TangleGeneral.FramedFunctions.Proofs.PathFrame
import Canon.TangleGeneral.FramedFunctions.Proofs.Reading
import Canon.TangleGeneral.Labels.Proofs.Invariance

/-!
# Labels which keep a frame

A framed tangle has at each point the frame of its path of planes.  Along a deformation the frames
move and differ from those of the continued paths by invertible matrices.  So the labels carry a
path of invertible matrices which ends at the identity, a contractible choice: the frame of a
label is that of its path combined by the first matrix.  Then in every dimension values are read
as frames with labels and continue along paths of these exactly, and any condition on the data of
critical points is a class of values.

## Main definitions

* `TangleGeneral.FramedFunctions.combineFrame v a`: the combinations of a frame by a matrix.
* `TangleGeneral.FramedFunctions.FrameChange n`: paths of invertible matrices to the identity.
* `TangleGeneral.FramedFunctions.frameLabelPlane e n L`: the labels over the base plane.
* `TangleGeneral.FramedFunctions.frameLabelReading`: the reading of these labels.
-/

open Set Filter Canon.Bordism Module HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Sites (frameCoords frameCoords_combination continuousAt_frameCoords)
open TangleGeneral.Continuous (Plane PlanePath IsPlanePath)
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {e n : ℕ}

/-- The combinations of the vectors of a frame by the rows of a matrix. -/
def combineFrame (v : Fin n → Canon.Bordism.Ambient n) (a : Fin n → Fin n → ℝ) (i : Fin n) :
    Canon.Bordism.Ambient n :=
  ∑ j, a i j • v j

/-- Combinations lie in the span of the frame. -/
theorem combineFrame_mem (v : Fin n → Canon.Bordism.Ambient n) (a : Fin n → Fin n → ℝ)
    (i : Fin n) : combineFrame v a i ∈ Submodule.span ℝ (range v) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))

/-- The linear map which combines a frame. -/
theorem combineFrame_eq_linearCombination (v : Fin n → Canon.Bordism.Ambient n)
    (a : Fin n → Fin n → ℝ) : combineFrame v a = Fintype.linearCombination ℝ v ∘ a :=
  funext fun i ↦ (Fintype.linearCombination_apply ℝ v (a i)).symm

/-- Combinations are independent when the matrix is and the frame is. -/
theorem linearIndependent_combineFrame {v : Fin n → Canon.Bordism.Ambient n}
    {a : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v) (ha : LinearIndependent ℝ a) :
    LinearIndependent ℝ (combineFrame v a) := by
  rw [combineFrame_eq_linearCombination]
  exact ha.map' _ (LinearMap.ker_eq_bot.2 hv.fintypeLinearCombination_injective)

/-- A matrix with independent combinations is independent. -/
theorem linearIndependent_of_combineFrame {v : Fin n → Canon.Bordism.Ambient n}
    {a : Fin n → Fin n → ℝ} (h : LinearIndependent ℝ (combineFrame v a)) :
    LinearIndependent ℝ a := by
  rw [combineFrame_eq_linearCombination] at h
  exact LinearIndependent.of_comp _ h

/-- Combinations are continuous. -/
theorem continuous_combineFrame : Continuous fun p : (Fin n → Canon.Bordism.Ambient n) ×
    (Fin n → Fin n → ℝ) ↦ combineFrame p.1 p.2 := by
  unfold combineFrame
  fun_prop

/-- Vectors with at most `e` coordinates of space are determined by these and the times. -/
theorem eq_zero_of_projLinear_eq_zero {v : Canon.Bordism.Ambient n} (hv : ∀ j, e ≤ j → v.1 j = 0)
    (h : projLinear n e v = 0) : v = 0 := by
  have h' : inclLinear n e (projLinear n e v) = v :=
    Prod.ext (funext fun j ↦ by
      by_cases hj : j < e
      · simp [inclLinear, projLinear, hj]
      · simp [inclLinear, projLinear, hj, hv j (not_lt.1 hj)]) rfl
  rw [← h', h, map_zero]

/-- The first coordinates of a frame in space are independent. -/
theorem linearIndependent_projLinear {v : Fin n → Canon.Bordism.Ambient n} (hv : IsFrameIn e v) :
    LinearIndependent ℝ fun i ↦ projLinear n e (v i) := by
  refine hv.1.map (f := (projLinear n e).toLinearMap) (Submodule.disjoint_def.2 fun x hx hx' ↦ ?_)
  refine eq_zero_of_projLinear_eq_zero (fun j hj ↦ ?_) (LinearMap.mem_ker.1 hx')
  clear hx'
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact hv.2 i j hj
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The matrix of a frame in another, in the first `e` coordinates of space and the times. -/
def frameMatrix (e : ℕ) (v w : Fin n → Canon.Bordism.Ambient n) (i : Fin n) : Fin n → ℝ :=
  frameCoords (fun j ↦ projLinear n e (v j)) (projLinear n e (w i))

/-- The matrix of combinations is the matrix. -/
theorem frameMatrix_combineFrame {v : Fin n → Canon.Bordism.Ambient n} (hv : IsFrameIn e v)
    (a : Fin n → Fin n → ℝ) : frameMatrix e v (combineFrame v a) = a := by
  funext i
  simp only [frameMatrix, combineFrame, map_sum, map_smul]
  simpa [map_sum, map_smul] using frameCoords_combination (linearIndependent_projLinear hv) (a i)

/-- A frame of the span is combined by its matrix. -/
theorem combineFrame_frameMatrix {v w : Fin n → Canon.Bordism.Ambient n} (hv : IsFrameIn e v)
    (hw : ∀ i, w i ∈ Submodule.span ℝ (range v)) : combineFrame v (frameMatrix e v w) = w := by
  choose a ha using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hw i)
  obtain rfl : w = combineFrame v a := funext fun i ↦ (ha i).symm
  rw [frameMatrix_combineFrame hv]

/-- Matrices of frames vary continuously. -/
theorem continuous_frameMatrix {X : Type*} [TopologicalSpace X]
    {v w : X → Fin n → Canon.Bordism.Ambient n} (hv : Continuous v) (hw : Continuous w)
    (h : ∀ x, IsFrameIn e (v x)) : Continuous fun x ↦ frameMatrix e (v x) (w x) := by
  have hc : Continuous fun x ↦ frameCoords fun j ↦ projLinear n e (v x j) :=
    continuous_iff_continuousAt.2 fun x ↦
      (continuousAt_frameCoords (linearIndependent_projLinear (h x))).comp'
        (continuous_pi fun j ↦ (projLinear n e).continuous.comp
          ((continuous_apply j).comp hv)).continuousAt
  exact continuous_pi fun i ↦
    hc.clm_apply ((projLinear n e).continuous.comp ((continuous_apply i).comp hw))

/-- Paths of invertible matrices which end at the identity. -/
abbrev FrameChange (n : ℕ) : Type :=
  {M : C(I, Fin n → Fin n → ℝ) //
    (∀ t, LinearIndependent ℝ (M t)) ∧ M 1 = fun i ↦ Pi.single i 1}

/-- A change continued along matrices, backwards and then along the change. -/
def writeChange (M : FrameChange n) (C : I → Fin n → Fin n → ℝ) (r : I) : FrameChange n :=
  haveI := Classical.dec
  if h : (Continuous fun t ↦ trackPath C M.1 r t) ∧
      ∀ t, LinearIndependent ℝ (trackPath C M.1 r t) then
    ⟨⟨_, h.1⟩, h.2, (trackPath_one C M.1 r).trans M.2.2⟩
  else M

variable {M : FrameChange n} {C : I → Fin n → Fin n → ℝ}

/-- The continued change at a time. -/
theorem writeChange_apply (hC : Continuous C) (hi : ∀ t, LinearIndependent ℝ (C t))
    (h₀ : C 0 = M.1 0) (r t : I) : (writeChange M C r).1 t = trackPath C M.1 r t := by
  have hc : Continuous fun t ↦ trackPath C M.1 r t :=
    continuous_trackPath (f := fun _ ↦ C) (γ := fun _ ↦ M.1) (hC.comp continuous_snd)
      (M.1.continuous.comp continuous_snd) continuous_const continuous_id fun _ ↦ h₀
  have hl : ∀ t, LinearIndependent ℝ (trackPath C M.1 r t) := fun t ↦ by
    unfold trackPath
    split_ifs
    exacts [hi _, M.2.1 _]
  rw [writeChange, dif_pos ⟨hc, hl⟩]
  rfl

/-- Continued by nothing it is the old change. -/
theorem writeChange_zero (h₀ : C 0 = M.1 0) : writeChange M C 0 = M := by
  rw [writeChange]
  split_ifs
  · exact Subtype.ext (ContinuousMap.ext fun t ↦ trackPath_of_zero h₀ t)
  · rfl

/-- Continued changes vary continuously. -/
theorem continuous_writeChange {X : Type*} [TopologicalSpace X] {M : X → FrameChange n}
    {C : X → I → Fin n → Fin n → ℝ} {r : X → I} (hM : Continuous M)
    (hC : Continuous fun q : X × I ↦ C q.1 q.2) (hr : Continuous r)
    (hi : ∀ x t, LinearIndependent ℝ (C x t)) (h₀ : ∀ x, C x 0 = (M x).1 0) :
    Continuous fun x ↦ writeChange (M x) (C x) (r x) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  refine (continuous_trackPath (f := fun p : X × I ↦ C p.1) (γ := fun p : X × I ↦ (M p.1).1)
    (hC.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) ?_
    (hr.comp continuous_fst) continuous_snd fun p ↦ h₀ p.1).congr fun p ↦
      (writeChange_apply (hC.comp (Continuous.prodMk_right p.1)) (hi p.1) (h₀ p.1) _ _).symm
  exact continuous_eval.comp (((continuous_subtype_val.comp hM).comp
    (continuous_fst.comp continuous_fst)).prodMk continuous_snd)

/-- The labels with a change of frames, over the base plane. -/
def frameLabelPlane (e n : ℕ) (L : Type) [TopologicalSpace L] :
    C(L × FrameChange (n + 1), Plane e (n + 1)) :=
  ContinuousMap.const _ (basePoint 0 e (n + 1))

variable {L : Type} [TopologicalSpace L]

/-- The frame and the label of a label with a change. -/
def readFrameLabel (z : PathSpace (frameLabelPlane e n L)) :
    (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L :=
  (combineFrame (pathFrame z.1.2) (z.1.1.2.1 0), z.1.1.1)

/-- Reading is continuous. -/
theorem continuous_readFrameLabel : Continuous (readFrameLabel (e := e) (n := n) (L := L)) :=
  (continuous_combineFrame.comp
    ((continuous_pathFrame.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      ((ContinuousEvalConst.continuous_eval_const 0).comp (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))))).prodMk
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))

/-- The matrices in the frames of the continued paths. -/
def trackMatrix (γ : PlanePath e (n + 1)) (f : I → Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
    (s : I) : Fin (n + 1) → Fin (n + 1) → ℝ :=
  frameMatrix e (pathFrame (writePath γ f s)) (f s)

/-- A label continued along a path of frames and labels. -/
def writeFrameLabel (z : PathSpace (frameLabelPlane e n L))
    (f : I → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L) (r : I) :
    PathSpace (frameLabelPlane e n L) :=
  ⟨(((f r).2, writeChange z.1.1.2 (trackMatrix z.1.2 fun t ↦ (f t).1) r),
      writePath z.1.2 (fun t ↦ (f t).1) r),
    (writePath_end z.1.2 (fun t ↦ (f t).1) r).trans z.2⟩

/-- A label is admissible for a tangent space without heights to which its path is normal. -/
def IsAdmissibleLabel (W : Submodule ℝ (Canon.Bordism.Ambient (e + (n + 1))))
    (z : PathSpace (frameLabelPlane e n L)) : Prop :=
  IsPlanePath W z.1.2 ∧ ∀ w ∈ W, w.1 = 0

/-- The paths of these labels end at the base plane. -/
theorem toSubmodule_end (z : PathSpace (frameLabelPlane e n L)) :
    (z.1.2 1).toSubmodule = basePlane 0 e (n + 1) := by
  rw [z.2]
  exact Submodule.range_starProjection _

/-- The frame of a path is a frame in space. -/
theorem isFrameIn_pathFrame {W : Submodule ℝ (Canon.Bordism.Ambient (e + (n + 1)))}
    {γ : PlanePath e (n + 1)} (hγ : (γ 1).toSubmodule = basePlane 0 e (n + 1))
    (h : IsPlanePath W γ) (h0 : ∀ w ∈ W, w.1 = 0) : IsFrameIn e (pathFrame γ) :=
  ⟨(isAdmissible_pathFrame hγ h h0).1, fun i _ hj ↦ pathFrame_fst_eq_zero γ i hj⟩

/-- An admissible frame of `n + 1` vectors spans a space of that dimension. -/
theorem span_eq_of_isAdmissible {W : Submodule ℝ (Canon.Bordism.Ambient (n + 1))}
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hv : (frameType (n + 1) (n + 1)).IsAdmissible W v) (hW : finrank ℝ W = n + 1) :
    Submodule.span ℝ (range v) = W := by
  have := Module.finite_of_finrank_eq_succ hW
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hv.2)) ?_
  rw [finrank_span_eq_card hv.1, hW, Fintype.card_fin]

/-- A frame in space spans a space without heights. -/
theorem fst_eq_zero_of_mem_frameSpan {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hv : IsFrameIn e v) : ∀ w ∈ frameSpan e v, w.1 = 0 := by
  rintro _ ⟨x, hx, rfl⟩
  change (fun j ↦ x.1 (j + e)) = 0
  funext j
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hv.2 i (j + e) (Nat.le_add_left e j)
  | zero => rfl
  | add a b _ _ ha hb => simp_all
  | smul c a _ ha => simp_all

section Admissible

variable {W : Submodule ℝ (Canon.Bordism.Ambient (e + (n + 1)))}
  {z : PathSpace (frameLabelPlane e n L)} (hz : IsAdmissibleLabel W z)

include hz

/-- The read frame frames the tangent space. -/
theorem isAdmissible_readFrameLabel :
    (frameType (n + 1) (n + 1)).IsAdmissible
      (W.map (prependTimesEquiv e (n + 1)).toLinearMap) (readFrameLabel z).1 := by
  have h := isAdmissible_pathFrame (toSubmodule_end z) hz.1 hz.2
  exact ⟨linearIndependent_combineFrame h.1 (z.1.1.2.2.1 0), fun i ↦
    Submodule.span_le.2 (range_subset_iff.2 h.2) (combineFrame_mem _ _ i)⟩

variable (hW : finrank ℝ W = n + 1) {f : I → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L}
  (h₀ : f 0 = readFrameLabel z)

include hW h₀

/-- The plane of the first frame is the first plane. -/
theorem framePlane_start : framePlane (k := e) (f 0).1 = z.1.2 0 := by
  have h := isAdmissible_readFrameLabel hz
  rw [← h₀] at h
  have hfr : IsFrameIn e (f 0).1 := by
    refine ⟨h.1, fun i j hj ↦ ?_⟩
    obtain ⟨w, hw, he⟩ := h.2 i
    rw [← he]
    change ((prependTimesEquiv e (n + 1)) w).1 j = 0
    rw [prependTimesEquiv_fst, dif_neg (by omega), hz.2 w hw]
    rfl
  refine RealGrassmannian.eq_of_toSubmodule_eq ?_
  rw [toSubmodule_framePlane hfr, frameSpan,
    span_eq_of_isAdmissible h ((LinearEquiv.finrank_map_eq _ _).trans hW), hz.1]
  congr 2
  rw [← Submodule.map_comp]
  refine Eq.trans (congrArg (Submodule.map · W) ?_) (Submodule.map_id W)
  exact LinearMap.ext (prependTimesEquiv e (n + 1)).symm_apply_apply

/-- At time zero nothing changes. -/
theorem writeFrameLabel_zero : writeFrameLabel z f 0 = z := by
  have hp : writePath z.1.2 (fun t ↦ (f t).1) 0 = z.1.2 :=
    writePath_zero (framePlane_start hz hW h₀)
  have hC : trackMatrix z.1.2 (fun t ↦ (f t).1) 0 = z.1.1.2.1 0 := by
    rw [trackMatrix, hp]
    change frameMatrix e _ (f 0).1 = _
    rw [h₀]
    exact frameMatrix_combineFrame (isFrameIn_pathFrame (toSubmodule_end z) hz.1 hz.2) _
  refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) hp)
  · exact congrArg Prod.snd h₀
  · exact writeChange_zero hC

variable (hf : Continuous f) (hfr : ∀ t, IsFrameIn e (f t).1) (r : I)

include hf hfr

/-- A continued label is admissible for the span of the frame at the time. -/
theorem isAdmissible_writeFrameLabel :
    IsAdmissibleLabel (frameSpan e (f r).1) (writeFrameLabel z f r) :=
  ⟨isPlanePath_writePath (continuous_fst.comp hf) hfr (framePlane_start hz hW h₀) r,
    fst_eq_zero_of_mem_frameSpan (hfr r)⟩

/-- The frames of the continued paths are frames in space. -/
theorem isFrameIn_trackFrame :
    IsFrameIn e (pathFrame (writePath z.1.2 (fun t ↦ (f t).1) r)) :=
  isFrameIn_pathFrame (toSubmodule_end (writeFrameLabel z f r))
    (isAdmissible_writeFrameLabel hz hW h₀ hf hfr r).1
    (isAdmissible_writeFrameLabel hz hW h₀ hf hfr r).2

/-- The matrices combine the frames of the continued paths to the frames. -/
theorem combineFrame_trackMatrix :
    combineFrame (pathFrame (writePath z.1.2 (fun t ↦ (f t).1) r))
      (trackMatrix z.1.2 (fun t ↦ (f t).1) r) = (f r).1 := by
  refine combineFrame_frameMatrix (isFrameIn_trackFrame hz hW h₀ hf hfr r) fun i ↦ ?_
  have hA := isAdmissible_writeFrameLabel hz hW h₀ hf hfr r
  have h := isAdmissible_pathFrame (toSubmodule_end (writeFrameLabel z f r)) hA.1 hA.2
  refine (span_eq_of_isAdmissible (v := pathFrame (writePath z.1.2 (fun t ↦ (f t).1) r)) h (by
    rw [LinearEquiv.finrank_map_eq, frameSpan, LinearEquiv.finrank_map_eq,
      finrank_span_eq_card (hfr r).1, Fintype.card_fin])).ge ?_
  exact ⟨_, ⟨_, Submodule.subset_span (mem_range_self i), rfl⟩,
    (prependTimesEquiv e (n + 1)).apply_symm_apply _⟩

/-- The matrices begin at the change, are continuous and invertible. -/
theorem trackMatrix_props :
    trackMatrix z.1.2 (fun t ↦ (f t).1) 0 = z.1.1.2.1 0 ∧
      Continuous (trackMatrix z.1.2 fun t ↦ (f t).1) ∧
      ∀ s, LinearIndependent ℝ (trackMatrix z.1.2 (fun t ↦ (f t).1) s) := by
  refine ⟨?_, continuous_frameMatrix (continuous_pathFrame.comp (continuous_writePath
    continuous_const ((continuous_fst.comp hf).comp continuous_snd) continuous_id
    (fun _ ↦ hfr) fun _ ↦ framePlane_start hz hW h₀)) (continuous_fst.comp hf)
    fun s ↦ isFrameIn_trackFrame hz hW h₀ hf hfr s, fun s ↦ ?_⟩
  · have h := congrArg Subtype.val (writeFrameLabel_zero hz hW h₀)
    rw [trackMatrix, show writePath z.1.2 (fun t ↦ (f t).1) 0 = z.1.2 from congrArg Prod.snd h, h₀]
    exact frameMatrix_combineFrame (isFrameIn_pathFrame (toSubmodule_end z) hz.1 hz.2) _
  · refine linearIndependent_of_combineFrame
      (v := pathFrame (writePath z.1.2 (fun t ↦ (f t).1) s)) ?_
    rw [combineFrame_trackMatrix hz hW h₀ hf hfr s]
    exact (hfr s).1

/-- A continued label is read as the frame and label at the time. -/
theorem readFrameLabel_writeFrameLabel : readFrameLabel (writeFrameLabel z f r) = f r := by
  obtain ⟨h0, hc, hi⟩ := trackMatrix_props hz hW h₀ hf hfr
  refine Prod.ext ?_ rfl
  change combineFrame _ ((writeChange _ _ r).1 0) = _
  rw [writeChange_apply hc hi h0, trackPath_zero]
  exact combineFrame_trackMatrix hz hW h₀ hf hfr r

end Admissible

/-- Continued labels vary continuously. -/
theorem continuous_writeFrameLabel {X : Type} [TopologicalSpace X]
    {v : X → PathSpace (frameLabelPlane e n L)}
    {f : X → I → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L} {r : X → I}
    (hv : Continuous v) (hf : Continuous ↿f) (hr : Continuous r)
    (hadm : ∀ x, ∃ W, IsAdmissibleLabel W (v x) ∧ finrank ℝ W = n + 1)
    (hfr : ∀ x t, IsFrameIn e (f x t).1) (h₀ : ∀ x, f x 0 = readFrameLabel (v x)) :
    Continuous fun x ↦ writeFrameLabel (v x) (f x) (r x) := by
  choose W hW hWd using hadm
  have hfx : ∀ x, Continuous (f x) := fun x ↦ hf.comp (Continuous.prodMk_right x)
  have hγ : Continuous fun x ↦ (v x).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp hv)
  have hf₁ : Continuous fun q : X × I ↦ (f q.1 q.2).1 := continuous_fst.comp hf
  have hstart : ∀ x, framePlane (f x 0).1 = (v x).1.2 0 := fun x ↦
    framePlane_start (hW x) (hWd x) (h₀ x)
  have hC : Continuous fun q : X × I ↦ trackMatrix (v q.1).1.2 (fun t ↦ (f q.1 t).1) q.2 :=
    continuous_frameMatrix (continuous_pathFrame.comp (continuous_writePath
      (hγ.comp continuous_fst)
      (f := fun (q : X × I) t ↦ (f q.1 t).1)
      (hf₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
      (fun q ↦ hfr q.1) fun q ↦ hstart q.1)) hf₁
      fun q ↦ isFrameIn_trackFrame (hW q.1) (hWd q.1) (h₀ q.1) (hfx q.1) (hfr q.1) q.2
  have hM : Continuous fun x ↦ writeChange (v x).1.1.2
      (trackMatrix (v x).1.2 fun t ↦ (f x t).1) (r x) :=
    continuous_writeChange (continuous_snd.comp (continuous_fst.comp
      (continuous_subtype_val.comp hv))) hC hr
      (fun x ↦ (trackMatrix_props (hW x) (hWd x) (h₀ x) (hfx x) (hfr x)).2.2)
      fun x ↦ (trackMatrix_props (hW x) (hWd x) (h₀ x) (hfx x) (hfr x)).1
  exact ((((continuous_snd.comp hf).comp (continuous_id.prodMk hr)).prodMk hM).prodMk
    (continuous_writePath hγ hf₁ hr hfr hstart)).subtype_mk _

/-- The labels with a change whose data at a point meet a condition. -/
def HasFrameDataAt (Q : CriticalData (n + 1) L → Prop)
    (U : Set (Canon.Bordism.Ambient (e + (n + 1)))) (p : Canon.Bordism.Ambient (e + (n + 1)))
    (z : PathSpace (frameLabelPlane e n L)) : Prop :=
  HasDataAt Q (prependTimesEquiv e (n + 1) '' U) (prependTimesEquiv e (n + 1) p) (readFrameLabel z)

/-- **The reading of labels with a change of frames**, in every dimension and for every condition
on the data of critical points. -/
def frameLabelReading (Q : CriticalData (n + 1) L → Prop) :
    FramedReading e n L (PathSpace (frameLabelPlane e n L)) IsAdmissibleLabel
      (HasFrameDataAt Q) Q where
  read := readFrameLabel
  write := writeFrameLabel
  continuous_read hv _ := continuous_readFrameLabel.comp hv
  isAdmissible_read h _ := isAdmissible_readFrameLabel h
  write_zero h hW h₀ := writeFrameLabel_zero h hW h₀
  adm_write r h hW hf hfr h₀ := isAdmissible_writeFrameLabel h hW h₀ hf hfr r
  continuous_write := continuous_writeFrameLabel
  good_read _ _ _ _ h := h
  good_write r _ _ _ h hW hf hfr h₀ _ hdata := by
    rw [HasFrameDataAt, readFrameLabel_writeFrameLabel h hW h₀ hf hfr r]
    exact hdata

end TangleGeneral.FramedFunctions
