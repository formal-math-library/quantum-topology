import Canon.Lemmas.Tangle.Higher.Limit.ComplPlane
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates
import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.Continuous.Proofs.Path
import Canon.TangleGeneral.FramedFunctions.Proofs.FramingLift
import Canon.TangleGeneral.FramedFunctions.Proofs.Reading

/-!
# Planes of frames in the walled model

A frame of a walled family of tangles, a family of bordisms with at most `k` coordinates of space,
is read in `ℝ^k × ℝ^(n+1)` by counting these coordinates as times again. The orthogonal complement
of its vectors there is a `k`-plane, continuous in the frame. So a path of frames that starts at a
frame of the initial plane of a path of planes continues that path: back along the frames, then
along the old path.

## Main definitions and results

* `TangleGeneral.FramedFunctions.framePlane v`: their planes, continuous in the frame.
* `TangleGeneral.FramedFunctions.writePath γ f r`: the path continued along frames up to `r`.
-/

open Set Canon.Bordism Module HigherTangle
open TangleGeneral.Continuous (Plane PlanePath IsPlanePath toEuclid)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.FramedFunctions

variable (k n : ℕ)

/-- A vector with coordinates of space counted as times again. -/
def timesVector : Ambient (n + 1) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  (toEuclid (k + (n + 1))).comp (prependTimesEquiv k (n + 1)).symm.toContinuousLinearMap

variable {k n}

/-- A vector with only the first `k` coordinates of space is given by its times. -/
theorem eq_zero_of_timesVector_eq_zero {v : Ambient (n + 1)} (hv : ∀ j, k ≤ j → v.1 j = 0)
    (h : timesVector k n v = 0) : v = 0 := by
  have h₂ : ((prependTimesEquiv k (n + 1)).symm v).2 = 0 := funext fun i ↦ by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) ↦ w (Sum.inr i)) h
    simpa [timesVector, Continuous.toEuclid_apply_inr] using this
  have h₁ : ((prependTimesEquiv k (n + 1)).symm v).1 = 0 :=
    funext fun j ↦ hv (j + k) (Nat.le_add_left k j)
  exact (prependTimesEquiv k (n + 1)).symm.map_eq_zero_iff.1 (Prod.ext h₁ h₂)

/-- The linear map of the vectors of a frame, read as times. -/
def frameEmbedding (v : Fin (n + 1) → Ambient (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).smulRight
    (timesVector k n (v i))

/-- The values of the linear map of a frame. -/
theorem frameEmbedding_apply (v : Fin (n + 1) → Ambient (n + 1))
    (c : EuclideanSpace ℝ (Fin (n + 1))) :
    frameEmbedding (k := k) v c = timesVector k n (∑ i, c i • v i) := by
  simp [frameEmbedding, map_sum]

/-- The linear map depends continuously on the frame. -/
theorem continuous_frameEmbedding : Continuous (frameEmbedding (k := k) (n := n)) :=
  continuous_clm_apply.2 fun c ↦ by
    simp only [frameEmbedding_apply]
    fun_prop

/-- The linear map of an independent frame in space is injective. -/
theorem injective_frameEmbedding {v : Fin (n + 1) → Ambient (n + 1)} (hv : IsFrameIn k v) :
    Function.Injective (frameEmbedding (k := k) v) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  rw [frameEmbedding_apply] at hc
  have h0 := eq_zero_of_timesVector_eq_zero (fun j hj ↦ by
    simp [Prod.fst_sum, Finset.sum_apply, hv.2 _ j hj]) hc
  ext i
  exact Fintype.linearIndependent_iff.1 hv.1 _ h0 i

/-- The range of the linear map is the span of the vectors, read as times. -/
theorem range_frameEmbedding (v : Fin (n + 1) → Ambient (n + 1)) :
    (frameEmbedding (k := k) v).range =
      (frameSpan k v).map (toEuclid (k + (n + 1))).toLinearMap := by
  rw [frameSpan, ← Submodule.map_comp]
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    refine ⟨∑ i, c i • v i, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i)), ?_⟩
    exact (frameEmbedding_apply v c).symm
  · rw [Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨EuclideanSpace.single i 1, ?_⟩
    refine (frameEmbedding_apply v _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp [timesVector]

open Classical in
/-- The plane normal to a frame, the coordinates of space counted as times; the base plane off
the frames. -/
def framePlane (v : Fin (n + 1) → Ambient (n + 1)) : Plane k (n + 1) :=
  if hv : IsFrameIn k v then
    complPlane (frameEmbedding (k := k) v) (injective_frameEmbedding hv) (by simp)
  else basePoint 0 k (n + 1)

/-- The plane of a frame is the orthogonal complement of the span of its vectors, read as times. -/
theorem toSubmodule_framePlane {v : Fin (n + 1) → Ambient (n + 1)} (hv : IsFrameIn k v) :
    (framePlane (k := k) v).toSubmodule =
      ((frameSpan k v).map (toEuclid (k + (n + 1))).toLinearMap)ᗮ := by
  rw [framePlane, dif_pos hv, toSubmodule_complPlane, range_frameEmbedding]

/-- A path starting at the plane of a frame is admissible for the span of the frame. -/
theorem isPlanePath_of_eq_framePlane {γ : PlanePath k (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
    (hv : IsFrameIn k v) (h : γ 0 = framePlane v) :
    IsPlanePath (frameSpan k v) γ :=
  (congrArg RealGrassmannian.toSubmodule h).trans (toSubmodule_framePlane hv)

/-- The plane depends continuously on the frame. -/
theorem continuousOn_framePlane :
    ContinuousOn (framePlane (k := k) (n := n)) {v | IsFrameIn k v} :=
  continuousOn_iff_continuous_domRestrict.2 <|
    (continuous_complPlane (c := 0 + k) (continuous_frameEmbedding.comp continuous_subtype_val)
      (fun v : {v : Fin (n + 1) → Ambient (n + 1) | IsFrameIn k v} ↦
        injective_frameEmbedding v.2) (by simp)).congr
      fun v ↦ by
        rw [Set.domRestrict_apply, framePlane, dif_pos (show IsFrameIn k v.1 from v.2)]
        rfl

/-- The planes along frames in space varying continuously vary continuously. -/
theorem continuous_framePlane_comp {X : Type*} [TopologicalSpace X]
    {f : X → Fin (n + 1) → Ambient (n + 1)} (hf : Continuous f)
    (hmem : ∀ x, IsFrameIn k (f x)) :
    Continuous fun x ↦ framePlane (k := k) (f x) :=
  continuousOn_framePlane.comp_continuous hf hmem

open Classical in
/-- A path of planes continued along a path of frames: back from the time `r` to the start, then
along the old path. Where these do not make a path it is the old path. -/
def writePath (γ : PlanePath k (n + 1)) (f : I → Fin (n + 1) → Ambient (n + 1)) (r : I) :
    PlanePath k (n + 1) :=
  if h : Continuous fun t ↦ trackPath (fun s ↦ framePlane (f s)) γ r t then ⟨_, h⟩ else γ

variable {γ : PlanePath k (n + 1)} {f : I → Fin (n + 1) → Ambient (n + 1)}

/-- The continued path at a time. -/
theorem writePath_apply (hf : Continuous f) (hmem : ∀ t, IsFrameIn k (f t))
    (h : framePlane (f 0) = γ 0) (r t : I) :
    writePath γ f r t = trackPath (fun s ↦ framePlane (f s)) γ r t := by
  have hc : Continuous fun t ↦ trackPath (fun s ↦ framePlane (f s)) γ r t :=
    continuous_trackPath (f := fun _ s ↦ framePlane (f s)) (γ := fun _ ↦ γ)
      ((continuous_framePlane_comp hf hmem).comp continuous_snd)
      (γ.continuous.comp continuous_snd) continuous_const continuous_id fun _ ↦ h
  rw [writePath, dif_pos hc]
  rfl

/-- The continued path starts at the plane of the last frame. -/
theorem writePath_start (hf : Continuous f) (hmem : ∀ t, IsFrameIn k (f t))
    (h : framePlane (f 0) = γ 0) (r : I) : writePath γ f r 0 = framePlane (f r) :=
  (writePath_apply hf hmem h r 0).trans (trackPath_zero _ _ r)

/-- The continued path is admissible for the span of the last frame. -/
theorem isPlanePath_writePath (hf : Continuous f) (hmem : ∀ t, IsFrameIn k (f t))
    (h : framePlane (f 0) = γ 0) (r : I) :
    IsPlanePath (frameSpan k (f r)) (writePath γ f r) :=
  isPlanePath_of_eq_framePlane (hmem r) (writePath_start hf hmem h r)

/-- The continued path has the end of the old one. -/
theorem writePath_end (γ : PlanePath k (n + 1)) (f : I → Fin (n + 1) → Ambient (n + 1)) (r : I) :
    writePath γ f r 1 = γ 1 := by
  by_cases h : Continuous fun t ↦ trackPath (fun s ↦ framePlane (f s)) γ r t
  · rw [writePath, dif_pos h]
    exact trackPath_one (fun s ↦ framePlane (f s)) γ r
  · rw [writePath, dif_neg h]

/-- Continued by nothing it is the old path. -/
theorem writePath_zero (h : framePlane (f 0) = γ 0) : writePath γ f 0 = γ := by
  by_cases hc : Continuous fun t ↦ trackPath (fun s ↦ framePlane (f s)) γ 0 t
  · refine ContinuousMap.ext fun t ↦ ?_
    rw [writePath, dif_pos hc]
    exact trackPath_of_zero (f := fun s ↦ framePlane (f s)) (γ := γ) h t
  · rw [writePath, dif_neg hc]

/-- Continued paths are continuous in the old path, the frames and the time. -/
theorem continuous_writePath {X : Type*} [TopologicalSpace X] {γ : X → PlanePath k (n + 1)}
    {f : X → I → Fin (n + 1) → Ambient (n + 1)} {r : X → I} (hγ : Continuous γ)
    (hf : Continuous fun q : X × I ↦ f q.1 q.2) (hr : Continuous r)
    (hmem : ∀ x t, IsFrameIn k (f x t)) (h : ∀ x, framePlane (f x 0) = γ x 0) :
    Continuous fun x ↦ writePath (γ x) (f x) (r x) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine (continuous_trackPath (f := fun p : X × I ↦ fun s ↦ framePlane (f p.1 s))
    (γ := fun p : X × I ↦ γ p.1) ?_ ?_ (hr.comp continuous_fst) continuous_snd
    fun p ↦ h p.1).congr fun p ↦ (writePath_apply (hf.comp (Continuous.prodMk_right p.1))
      (hmem p.1) (h p.1) (r p.1) p.2).symm
  · exact continuous_framePlane_comp (hf.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd)) fun q ↦ hmem _ _
  · exact continuous_eval.comp
      ((hγ.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)

end TangleGeneral.FramedFunctions
