import Canon.Geometry.Manifold.Symplectic.ControlledHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Bundle
open scoped Manifold ContDiff
noncomputable section

namespace RT.Witnesses.Geometry.Manifold.Symplectic.ControlledHamiltonian

/-- The closed unit interval `[0, 1]`, used as its own model space. -/
def UnitSeg : Type := Icc (0 : ℝ) 1

instance : TopologicalSpace UnitSeg := inferInstanceAs (TopologicalSpace (Icc (0 : ℝ) 1))

instance : CompactSpace UnitSeg := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1))

/-- The model with corners `[0, 1] ↪ ℝ` (the inclusion; its inverse is the projection onto
`[0, 1]`). -/
def unitSegModel : ModelWithCorners ℝ ℝ UnitSeg :=
  ModelWithCorners.ofConvexRange
    { toFun := fun x => (x : Icc (0 : ℝ) 1).1
      invFun := fun t => (projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1)
      source := univ
      target := Icc 0 1
      map_source' := fun x _ => (x : Icc (0 : ℝ) 1).2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => projIcc_val zero_le_one (x : Icc (0 : ℝ) 1)
      right_inv' := fun t ht => by simp [projIcc_of_mem zero_le_one ht] }
    rfl (convex_Icc 0 1) continuous_subtype_val (continuous_projIcc (h := zero_le_one))
    (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The Euclidean metric on `[0, 1]`: `g x v = (w ↦ w v)`. -/
abbrev segMetric :
    ∀ x : UnitSeg, TangentSpace unitSegModel x ≃ₗ[ℝ] (TangentSpace unitSegModel x →L[ℝ] ℝ) :=
  fun _ => ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ

/-- The smoothed absolute value `t ↦ χ(2|t| - 1) |t|`: `0` for `|t| ≤ 1/2`, `|t|` for `|t| ≥ 1`. -/
def smoothAbs (t : ℝ) : ℝ := Real.smoothTransition (2 * |t| - 1) * |t|

lemma smoothAbs_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : smoothAbs t = |t| := by
  rw [smoothAbs, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma contDiff_smoothAbs : ContDiff ℝ ∞ smoothAbs := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    have : ∀ᶠ s in nhds (0 : ℝ), |s| < 1 / 2 := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [this] with s hs
    rw [smoothAbs, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · exact ((Real.smoothTransition.contDiff.contDiffAt).comp t
      ((contDiffAt_const.mul (contDiffAt_abs ht)).sub contDiffAt_const)).mul (contDiffAt_abs ht)

/-- The point `0 ∈ [0, 1]`. -/
def segZero : UnitSeg := (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)

/-- `T*[0, 1]`, the cotangent bundle of the interval. -/
abbrev SegCotangent : Type := Manifold.CotangentBundle unitSegModel UnitSeg

/-- The trivialization of `T*[0, 1]` at `b`; it is global (one chart). -/
abbrev segTriv (b : UnitSeg) :=
  trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x : UnitSeg => TangentSpace unitSegModel x →L[ℝ] Trivial UnitSeg ℝ x) b

lemma segTriv_baseSet (b : UnitSeg) : (segTriv b).baseSet = univ := by
  rw [hom_trivializationAt_baseSet]
  simp [chartAt_self_eq]

lemma mem_segTriv_source (b : UnitSeg) (p : SegCotangent) : p ∈ (segTriv b).source := by
  rw [Trivialization.mem_source, segTriv_baseSet]
  exact mem_univ _

lemma tangentTriv_symmL (b x : UnitSeg) (v : ℝ) :
    (trivializationAt ℝ (TangentSpace unitSegModel) b).symmL ℝ x v = v := by
  have hx : x ∈ (trivializationAt ℝ (TangentSpace unitSegModel) b).baseSet := by
    simp [chartAt_self_eq]
  have h := (trivializationAt ℝ (TangentSpace unitSegModel) b).symmL_continuousLinearMapAt
    (R := ℝ) hx v
  have h2 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx v
  rw [trivializationAt_model_space_apply] at h2
  exact Eq.trans (congrArg _ h2.symm) h

/-- The fibre coordinate `ξ ∈ ℝ →L[ℝ] ℝ` of a point `(x, ξ)` of `T*[0, 1]`. -/
def segCoord (p : SegCotangent) : ℝ →L[ℝ] ℝ := p.2

lemma segTriv_snd (b : UnitSeg) (p : SegCotangent) : (segTriv b p).2 = segCoord p := by
  rw [segTriv, hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  ext
  simp [segCoord, tangentTriv_symmL]
  rfl

/-- The controlled Hamiltonian's function `H(x, ξ) = χ(2|ξ(1)| - 1) |ξ(1)|` on `T*[0, 1]`. -/
def segHamiltonian (p : SegCotangent) : ℝ := smoothAbs (segCoord p 1)

lemma covectorNorm_segMetric (p : SegCotangent) :
    CotangentSpace.covectorNorm (segMetric p.proj) p.2 = |segCoord p 1| := by
  have h : ∀ c : ℝ, segCoord p c = c * segCoord p 1 := fun c => by
    simpa using map_smul (segCoord p) c 1
  show √(segCoord p (segCoord p 1)) = _
  rw [h, Real.sqrt_mul_self_eq_abs]

lemma contMDiff_segHamiltonian :
    ContMDiff (unitSegModel.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ segHamiltonian := by
  have he : ContMDiff (unitSegModel.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (unitSegModel.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
      (segTriv segZero) := fun p =>
    ((segTriv segZero).contMDiffOn p (mem_segTriv_source _ p)).contMDiffAt
      ((segTriv segZero).open_source.mem_nhds (mem_segTriv_source _ p))
  have hf : ContMDiff 𝓘(ℝ, ℝ →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞ fun ξ : ℝ →L[ℝ] ℝ => smoothAbs (ξ 1) :=
    contMDiff_iff_contDiff.2
      (contDiff_smoothAbs.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff)
  convert hf.comp (contMDiff_snd.comp he) using 1
  funext p
  simp [segHamiltonian, segTriv_snd]

/-- The exceptional compact set `{(x, ξ) : |ξ(1)| ≤ 1}` of `T*[0, 1]`, as the image of
`[0, 1] × [-1, 1]` under `(x, t) ↦ (x, t · id)`. -/
def segExceptional : Set SegCotangent :=
  (fun q : UnitSeg × ℝ =>
    (segTriv segZero).toOpenPartialHomeomorph.symm (q.1, q.2 • ContinuousLinearMap.id ℝ ℝ)) ''
    (univ ×ˢ Icc (-1) 1)

lemma isCompact_segExceptional : IsCompact segExceptional := by
  refine (isCompact_univ.prod isCompact_Icc).image_of_continuousOn ?_
  refine (segTriv segZero).toOpenPartialHomeomorph.continuousOn_symm.comp
    (continuous_fst.prodMk (continuous_snd.smul continuous_const)).continuousOn ?_
  intro q _
  rw [(segTriv segZero).target_eq, segTriv_baseSet]
  simp

lemma one_le_of_not_mem_segExceptional {p : SegCotangent} (hp : p ∉ segExceptional) :
    1 ≤ |segCoord p 1| := by
  by_contra h
  refine hp ⟨(p.proj, segCoord p 1), ⟨mem_univ _, abs_le.1 (not_le.1 h).le⟩, ?_⟩
  have hξ : segCoord p 1 • ContinuousLinearMap.id ℝ ℝ = segCoord p := by
    ext
    simp
  have hq : ((p.proj, segCoord p 1 • ContinuousLinearMap.id ℝ ℝ) : UnitSeg × (ℝ →L[ℝ] ℝ)) =
      (segTriv segZero).toOpenPartialHomeomorph p := by
    rw [hξ]
    exact Prod.ext ((segTriv segZero).coe_fst (mem_segTriv_source _ p)).symm
      (segTriv_snd segZero p).symm
  simp only [hq]
  exact (segTriv segZero).toOpenPartialHomeomorph.left_inv (mem_segTriv_source _ p)

lemma segMetric_symm (x : UnitSeg) (v w : ℝ) : segMetric x v w = segMetric x w v :=
  mul_comm w v

lemma segMetric_pos (x : UnitSeg) (v : ℝ) (hv : v ≠ 0) : 0 < segMetric x v v :=
  mul_self_pos.2 hv

/-- A controlled Hamiltonian on the cotangent bundle of the compact Riemannian manifold
`X = [0, 1]` (Euclidean metric): the length function `|ξ|` smoothed near the zero section,
`H(x, ξ) = χ(2|ξ| - 1) |ξ|`, equal to `|ξ|` off the compact set `{|ξ| ≤ 1}`.
See more: nadler-zaslow-constructible-fukaya, §5.4.2, unnumbered (the characterisation used here:
over a compact `X` a controlled Hamiltonian is `|ξ|` smoothed near the zero section). -/
def segControlledHamiltonian : Manifold.ControlledHamiltonian segMetric where
  toFun := segHamiltonian
  contMDiff := contMDiff_segHamiltonian
  isControlledFunction := ⟨segExceptional, isCompact_segExceptional, fun p hp => by
    rw [covectorNorm_segMetric]
    exact smoothAbs_of_one_le (one_le_of_not_mem_segExceptional hp)⟩
  metric_symm := segMetric_symm
  metric_pos := segMetric_pos

end RT.Witnesses.Geometry.Manifold.Symplectic.ControlledHamiltonian
