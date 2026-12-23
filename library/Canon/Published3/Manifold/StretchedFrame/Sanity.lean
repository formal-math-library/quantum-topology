/-
Tests for the frames of metrics that are stretched along a neck.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Manifold.FrameCalculus
import Canon.Published3.Manifold.StretchedFrame
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for `Published3.Manifold.stretchedFrame`

* The functions `f_s` are smooth and at least `1` for finite `s`, `1` off the neck and for `s = 0`,
  and they tend to `f_∞`, which is `r⁻²` near the hypersurface.
* The new fields form a frame, and the square of the length of a vector for the new metric is the
  old one plus `(f_s(r) - 1)` times the square of the component along the normal field.
* The distance from the hypersurface for the new metric is computed, and the neck becomes
  arbitrarily long.
* Values on `ℝ³`, stretched along a coordinate plane.
-/

namespace Published3.Manifold.StretchedFrameSanity

open scoped _root_.Manifold ContDiff ENNReal Topology
open Filter Set _root_.Manifold

/-! ### The functions `f_s` -/

/-- Value: for `s = 0` the function is `1`. -/
theorem neckFactor_zero (r : ℝ) : neckFactor 0 r = 1 := by
  simp [neckFactor]

/-- Value: off the neck the function is `1`. -/
theorem neckFactor_of_one_le (s : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ |r|) : neckFactor s r = 1 := by
  rw [neckFactor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- Value: on the inner half of the neck the function is not smoothed. -/
theorem neckFactor_of_le_half {s : ℝ≥0∞} (hs : s ≠ 0) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    neckFactor s r = (1 + s⁻¹.toReal ^ 2) / (r ^ 2 + s⁻¹.toReal ^ 2) := by
  rw [neckFactor, Real.smoothTransition.one_of_one_le (by linarith), if_neg hs, one_mul,
    add_sub_cancel]

/-- Value: in the middle of the outer half the function is halfway between the two formulas. -/
theorem neckFactor_three_quarters : neckFactor 1 (3 / 4) = 57 / 50 := by
  have h : Real.smoothTransition (2 * (1 - |3 / 4|)) = 1 / 2 := by
    have h1 := (expNegInvGlue.pos_of_pos (one_half_pos (α := ℝ))).ne'
    rw [abs_of_pos (by norm_num), show (2 : ℝ) * (1 - 3 / 4) = 1 / 2 by norm_num,
      Real.smoothTransition, sub_half, ← two_mul, div_mul_cancel_right₀ h1, one_div]
  rw [neckFactor, h]
  norm_num

/-- Value: for `s = ∞` the function is `r⁻²` on the inner half of the neck. -/
theorem neckFactor_top {r : ℝ} (hr : |r| ≤ 1 / 2) : neckFactor ⊤ r = 1 / r ^ 2 := by
  simp [neckFactor_of_le_half ENNReal.top_ne_zero hr]

private theorem toReal_inv_pos {s : ℝ≥0∞} (h0 : s ≠ 0) (hs : s ≠ ⊤) : 0 < s⁻¹.toReal :=
  ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hs) (ENNReal.inv_ne_top.2 h0)

/-- Property: the function is smooth for finite `s`. -/
theorem contDiff_neckFactor {s : ℝ≥0∞} (hs : s ≠ ⊤) : ContDiff ℝ ∞ (neckFactor s) := by
  rcases eq_or_ne s 0 with rfl | h0
  · rw [funext neckFactor_zero]
    exact contDiff_const
  have ht := toReal_inv_pos h0 hs
  have h1 : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * (1 - |r|)) := by
    refine contDiff_iff_contDiffAt.2 fun r => ?_
    rcases eq_or_ne r 0 with rfl | hr
    · refine (contDiffAt_const (c := 1)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_half_pos] with r hr
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · exact Real.smoothTransition.contDiffAt.comp r
        (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_abs hr)))
  unfold neckFactor
  simp only [if_neg h0]
  refine contDiff_const.add (h1.mul (ContDiff.sub ?_ contDiff_const))
  exact contDiff_const.div ((contDiff_id.pow 2).add contDiff_const) fun r => by positivity

/-- Property: the function is at least `1` for finite `s`. -/
theorem one_le_neckFactor {s : ℝ≥0∞} (hs : s ≠ ⊤) (r : ℝ) : 1 ≤ neckFactor s r := by
  rcases eq_or_ne s 0 with rfl | h0
  · exact (neckFactor_zero r).ge
  rcases le_total 1 |r| with hr | hr
  · exact (neckFactor_of_one_le s hr).ge
  have ht := toReal_inv_pos h0 hs
  rw [neckFactor, if_neg h0]
  refine le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 ?_))
  rw [one_le_div (by positivity)]
  gcongr
  exact (sq_le_one_iff_abs_le_one r).2 hr

/-- Property: off the hypersurface the functions tend to that of the broken metric. -/
theorem tendsto_neckFactor {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun s => neckFactor s r) (𝓝 ⊤) (𝓝 (neckFactor ⊤ r)) := by
  have h : Tendsto (fun s : ℝ≥0∞ => s⁻¹.toReal) (𝓝 ⊤) (𝓝 (⊤⁻¹ : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal (by simp)).comp (tendsto_inv_iff.2 tendsto_id)
  have h1 : Tendsto (fun s : ℝ≥0∞ => 1 + Real.smoothTransition (2 * (1 - |r|)) *
      ((1 + s⁻¹.toReal ^ 2) / (r ^ 2 + s⁻¹.toReal ^ 2) - 1)) (𝓝 ⊤) (𝓝 (neckFactor ⊤ r)) := by
    rw [neckFactor, if_neg ENNReal.top_ne_zero]
    exact (((((h.pow 2).const_add 1).div ((h.pow 2).const_add _) (by simpa using hr)).sub_const
      1).const_mul _).const_add 1
  refine h1.congr' ?_
  filter_upwards [lt_mem_nhds ENNReal.zero_lt_top] with s hs
  rw [neckFactor, if_neg hs.ne']

/-! ### The stretched frame -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} [DecidableEq ι]
  {e : ι → (x : M) → TangentSpace I x} {U : Set M} {r : M → ℝ} {s : ℝ≥0∞}

/-- Value: for `s = 0` nothing changes. -/
theorem stretchedFrame_zero (e : ι → (x : M) → TangentSpace I x) (j : ι) (U : Set M) (r : M → ℝ) :
    stretchedFrame e j U r 0 = e := by
  simp [stretchedFrame, neckFactor_zero]

/-- Value: off the neck nothing changes. -/
theorem stretchedFrame_of_one_le (j : ι) {x : M} (hx : x ∈ U → 1 ≤ |r x|) (i : ι) :
    stretchedFrame e j U r s i x = e i x := by
  rcases eq_or_ne i j with rfl | h
  · by_cases h : x ∈ U
    · simp [stretchedFrame, neckFactor_of_one_le s (hx h)]
    · simp [stretchedFrame, h]
  · simp [stretchedFrame, h]

/-- The factors of the fields. -/
private noncomputable def factor (j : ι) (U : Set M) (r : M → ℝ) (s : ℝ≥0∞) (i : ι) (x : M) : ℝ :=
  open Classical in if i = j ∧ x ∈ U then (√(neckFactor s (r x)))⁻¹ else 1

private theorem stretchedFrame_apply (j i : ι) (x : M) :
    stretchedFrame e j U r s i x = factor j U r s i x • e i x := by
  rcases eq_or_ne i j with rfl | h
  · by_cases h : x ∈ U <;> simp [stretchedFrame, factor, h]
  · simp [stretchedFrame, factor, h]

omit [TopologicalSpace M] in
private theorem factor_ne_zero (hs : s ≠ ⊤) (j i : ι) (x : M) : factor j U r s i x ≠ 0 := by
  unfold factor
  split_ifs
  · exact inv_ne_zero (Real.sqrt_pos.2 (one_pos.trans_le (one_le_neckFactor hs _))).ne'
  · exact one_ne_zero

private theorem contMDiff_factor [IsManifold I ∞ M] (hs : s ≠ ⊤) (hU : IsOpen U)
    (hr : ContMDiffOn I 𝓘(ℝ) ∞ r U) (hc : IsClosed (U ∩ {x | |r x| ≤ 1})) (j i : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (factor j U r s i) := fun x => by
  have hf (t : ℝ) : 0 < neckFactor s t := one_pos.trans_le (one_le_neckFactor hs t)
  rcases ne_or_eq i j with hi | rfl
  · exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => if_neg fun h => hi h.1)
  by_cases hx : x ∈ U
  · have h1 : ContDiffAt ℝ ∞ (fun t => (√(neckFactor s t))⁻¹) (r x) :=
      ((contDiff_neckFactor hs).contDiffAt.sqrt (hf _).ne').inv (Real.sqrt_pos.2 (hf _)).ne'
    refine (h1.contMDiffAt.comp x (hr.contMDiffAt (hU.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact if_pos ⟨rfl, hy⟩
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds fun h => hx h.1] with y hy
    unfold factor
    split_ifs with h
    · rw [neckFactor_of_one_le s (le_of_not_ge fun h1 => hy ⟨h.2, h1⟩), Real.sqrt_one, inv_one]
    · rfl

/-- The new fields form a frame, for finite `s`. -/
theorem isLocalFrameOn_stretchedFrame [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hs : s ≠ ⊤) (hU : IsOpen U) (hr : ContMDiffOn I 𝓘(ℝ) ∞ r U)
    (hc : IsClosed (U ∩ {x | |r x| ≤ 1})) (j : ι) :
    IsLocalFrameOn I E ∞ (stretchedFrame e j U r s) univ := by
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun i => ?_⟩
  · rw [funext fun i => stretchedFrame_apply j i x]
    exact (he.linearIndependent hx).units_smul fun i => Units.mk0 _ (factor_ne_zero hs j i x)
  · refine (he.generating hx).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have h : e i x = (factor j U r s i x)⁻¹ • stretchedFrame e j U r s i x := by
      rw [stretchedFrame_apply, smul_smul, inv_mul_cancel₀ (factor_ne_zero hs j i x), one_smul]
    change e i x ∈ _
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact ((contMDiff_factor hs hU hr hc j i).contMDiffOn.smul_section (he.contMDiffOn i)).congr
      fun x _ => congrArg (Bundle.TotalSpace.mk x) (stretchedFrame_apply j i x)

/-- **The stretched metric**: on the collar the square of the length of a vector grows by
`(f_s(r) - 1)` times the square of its component along the normal field. -/
theorem sum_coeff_sq [Fintype ι] [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) (j : ι)
    (he' : IsLocalFrameOn I E ∞ (stretchedFrame e j U r s) univ) (hs : s ≠ ⊤) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) :
    ∑ i, he'.coeff i x v ^ 2 =
      ∑ i, he.coeff i x v ^ 2 + (neckFactor s (r x) - 1) * he.coeff j x v ^ 2 := by
  have hv : v = ∑ i, ((factor j U r s i x)⁻¹ * he.coeff i x v) • stretchedFrame e j U r s i x := by
    conv_lhs => rw [← (he.toBasisAt (mem_univ x)).sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stretchedFrame_apply, smul_smul, he.toBasisAt_coe (mem_univ x), mul_right_comm,
      inv_mul_cancel₀ (factor_ne_zero hs j i x), one_mul]
    simp [IsLocalFrameOn.coeff]
  have hc (i : ι) : he'.coeff i x v = (factor j U r s i x)⁻¹ * he.coeff i x v := by
    conv_lhs => rw [hv]
    exact he'.coeff_sum_smul (mem_univ x) _ i
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [hc, factor, if_pos ⟨rfl, hx⟩, inv_inv, mul_pow,
      Real.sq_sqrt (zero_le_one.trans (one_le_neckFactor hs _))]
    ring
  · intro i _ hi
    rw [hc, factor, if_neg (fun h => hi h.1), inv_one, one_mul, sub_self]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- **The distance from the hypersurface** for the stretched metric, near the hypersurface: it grows
by `1` along the new normal field and is constant along the other fields. -/
theorem frameDeriv_distance {j : ι} {x : M} (h0 : s ≠ 0) (hs : s ≠ ⊤) (hx : x ∈ U)
    (hr : MDifferentiableAt I 𝓘(ℝ) r x) (h : ∀ i, frameDeriv e i r x = if i = j then 1 else 0)
    (hx' : |r x| ≤ 1 / 2) (i : ι) :
    frameDeriv (stretchedFrame e j U r s) i
      (fun y => √(1 + s⁻¹.toReal ^ 2) * Real.arsinh (r y / s⁻¹.toReal)) x =
        if i = j then 1 else 0 := by
  have ht := toReal_inv_pos h0 hs
  set t := s⁻¹.toReal
  have hP : HasDerivAt (fun a => √(1 + t ^ 2) * Real.arsinh (a / t)) (√(neckFactor s (r x)))
      (r x) := by
    refine (((hasDerivAt_id (r x)).div_const t).arsinh.const_mul (√(1 + t ^ 2))).congr_deriv ?_
    have h3 : √(1 + (r x / t) ^ 2) = √(r x ^ 2 + t ^ 2) / t := by
      rw [eq_div_iff ht.ne', ← Real.sqrt_sq ht.le, ← Real.sqrt_mul (by positivity),
        Real.sqrt_sq ht.le]
      congr 1
      field_simp
      ring
    rw [neckFactor_of_le_half h0 hx', Real.sqrt_div (by positivity), id, h3, smul_eq_mul]
    change _ = √(1 + t ^ 2) / √(r x ^ 2 + t ^ 2)
    field_simp
  have h1 : frameDeriv e i (fun y => √(1 + t ^ 2) * Real.arsinh (r y / t)) x =
      √(neckFactor s (r x)) * frameDeriv e i r x := by
    rw [frameDeriv, show (fun y => √(1 + t ^ 2) * Real.arsinh (r y / t)) =
      (fun a => √(1 + t ^ 2) * Real.arsinh (a / t)) ∘ r from rfl,
      mfderiv_comp x hP.differentiableAt.mdifferentiableAt hr, mfderiv_eq_fderiv,
      hP.hasFDerivAt.fderiv]
    exact mul_comm _ _
  have h2 : frameDeriv (stretchedFrame e j U r s) i
      (fun y => √(1 + t ^ 2) * Real.arsinh (r y / t)) x =
        factor j U r s i x * frameDeriv e i (fun y => √(1 + t ^ 2) * Real.arsinh (r y / t)) x := by
    rw [frameDeriv, stretchedFrame_apply]
    exact map_smul _ _ _
  rw [h2, h1, h i, factor]
  rcases eq_or_ne i j with rfl | hi
  · simp [hx, (Real.sqrt_pos.2 (one_pos.trans_le (one_le_neckFactor hs (r x)))).ne']
  · simp [hi]

end General

/-- Property: the neck becomes arbitrarily long. -/
theorem exists_le_distance (L : ℝ) : ∃ s : ℝ≥0∞, s ≠ 0 ∧ s ≠ ⊤ ∧
    L ≤ √(1 + s⁻¹.toReal ^ 2) * Real.arsinh (1 / 2 / s⁻¹.toReal) := by
  have ha : 0 < 2 * Real.sinh (|L| + 1) := mul_pos two_pos (Real.sinh_pos_iff.2 (by positivity))
  refine ⟨ENNReal.ofReal (2 * Real.sinh (|L| + 1)), by simpa using ha, ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le, div_inv_eq_mul, ← mul_assoc,
    one_div_mul_cancel two_ne_zero, one_mul, Real.arsinh_sinh]
  have h : 1 ≤ √(1 + (2 * Real.sinh (|L| + 1))⁻¹ ^ 2) := Real.one_le_sqrt.2 (by simp; positivity)
  nlinarith [le_abs_self L, abs_nonneg L]

/-- Value on `ℝ³`, with the metric stretched along the plane `x₂ = 0`: for `s = 3/4` the normal
vectors of length `1` on the plane become shorter by the factor `4/5`. -/
theorem stretchedFrame_stdFrame_two :
    stretchedFrame stdFrame 2 univ (fun x => x 2) (3 / 4) 2 0 = (4 / 5 : ℝ) • stdFrame 2 0 := by
  have h : (√(neckFactor (3 / 4) 0))⁻¹ = 4 / 5 := by
    have h1 : (1 + (3 / 4 : ℝ≥0∞)⁻¹.toReal ^ 2) / (0 ^ 2 + (3 / 4 : ℝ≥0∞)⁻¹.toReal ^ 2) =
        (5 / 4 : ℝ) ^ 2 := by
      norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]
    rw [neckFactor_of_le_half (by simp) (by simp), h1, Real.sqrt_sq (by norm_num), inv_div]
  simp [stretchedFrame, h]

/-- Value on `ℝ³`: the vectors tangent to the plane are not changed. -/
theorem stretchedFrame_stdFrame_zero (s : ℝ≥0∞) :
    stretchedFrame stdFrame 2 univ (fun x => x 2) s 0 = stdFrame 0 := rfl

end Published3.Manifold.StretchedFrameSanity
