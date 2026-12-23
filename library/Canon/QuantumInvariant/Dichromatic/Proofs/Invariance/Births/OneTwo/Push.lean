/-
The radial push out of the oval of a born pair.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Shift
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The push out of the oval

About the point `-1` of the plane, with the coordinate `v` centred there, the born level has the
squared length `‖v‖² - (re v)³/3 - 2/3`, which rises along rays.  The plane outside the oval is
carried radially onto the punctured plane so that near the oval the new radius is the root of
this length and beyond the radius five quarters nothing moves.

## Main definitions

* `HandleCalculus.ovalQ`, `HandleCalculus.outsideOval`, `HandleCalculus.ovalPush`.
* `HandleCalculus.ovalRad θ Q`: the radius over the angle `θ` and the squared length `Q`.
-/

noncomputable section

open Set Filter Real Function
open scoped ContDiff Topology

namespace HandleCalculus

/-- The squared length of the born level about the point `-1`. -/
def ovalQ (v : ℂ) : ℝ := ‖v‖ ^ 2 - v.re ^ 3 / 3 - 2 / 3

/-- The plane outside the oval. -/
def outsideOval : Set ℂ := {v | 5 / 4 < ‖v‖ ∨ 1 / 2 < ‖v‖ ∧ 0 < ovalQ v}

/-- The new radius near the oval. -/
def pushRadius (v : ℂ) : ℝ :=
  smoothTransition (16 * ovalQ v - 1) * ‖v‖ +
    (1 - smoothTransition (16 * ovalQ v - 1)) * √(ovalQ v)

/-- The radial push out of the oval. -/
def ovalPush (v : ℂ) : ℂ := if 5 / 4 < ‖v‖ then v else (pushRadius v / ‖v‖) • v

/-- The squared length about `-1` is smooth. -/
theorem contDiff_ovalQ : ContDiff ℝ ∞ ovalQ :=
  ((contDiff_norm_sq ℝ).sub ((Complex.reCLM.contDiff.pow 3).div_const 3)).sub contDiff_const

/-- The derivative of the squared length along a ray. -/
theorem hasDerivAt_ovalQ_smul (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ovalQ (t • v)) (2 * t * ‖v‖ ^ 2 - t ^ 2 * v.re ^ 3) t := by
  refine (((((hasDerivAt_id' t).pow 2).mul_const (‖v‖ ^ 2)).sub
    ((((hasDerivAt_id' t).mul_const v.re).pow 3).div_const 3)).sub_const (2 / 3)
      |>.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp [ovalQ, mul_pow]
  · simp
    ring

/-- Within the radius two the squared length rises along rays. -/
theorem deriv_ovalQ_smul_pos {v : ℂ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) (h : t * ‖v‖ < 2) :
    0 < 2 * t * ‖v‖ ^ 2 - t ^ 2 * v.re ^ 3 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hre := Complex.abs_re_le_norm v
  have h1 : v.re ^ 3 ≤ ‖v‖ ^ 3 := by
    calc v.re ^ 3 ≤ |v.re ^ 3| := le_abs_self _
      _ = |v.re| ^ 3 := abs_pow _ _
      _ ≤ ‖v‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hre 3
  have h2 : 0 < t * ‖v‖ ^ 2 * (2 - t * ‖v‖) := mul_pos (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]

/-- Between the radii five quarters and two the squared length exceeds one eighth. -/
theorem lt_ovalQ {v : ℂ} (h1 : 5 / 4 ≤ ‖v‖) (h2 : ‖v‖ < 2) : 1 / 8 < ovalQ v := by
  have h3 : v.re ^ 3 ≤ ‖v‖ ^ 3 := by
    calc v.re ^ 3 ≤ |v.re ^ 3| := le_abs_self _
      _ = |v.re| ^ 3 := abs_pow _ _
      _ ≤ ‖v‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm v) 3
  rw [ovalQ]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)) (norm_nonneg v),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]

/-- Within the radius one half the squared length is negative. -/
theorem ovalQ_neg {v : ℂ} (h : ‖v‖ ≤ 1 / 2) : ovalQ v < 0 := by
  have h3 : -(v.re ^ 3) ≤ ‖v‖ ^ 3 := by
    calc -(v.re ^ 3) ≤ |v.re ^ 3| := neg_le_abs _
      _ = |v.re| ^ 3 := abs_pow _ _
      _ ≤ ‖v‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm v) 3
  rw [ovalQ]
  nlinarith [norm_nonneg v, pow_le_pow_left₀ (norm_nonneg v) h 2,
    pow_le_pow_left₀ (norm_nonneg v) h 3]

/-- Outside the oval is open. -/
theorem isOpen_outsideOval : IsOpen outsideOval :=
  (isOpen_lt continuous_const continuous_norm).union
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const contDiff_ovalQ.continuous))

/-- A point outside the oval is not the centre. -/
theorem ne_zero_of_mem_outsideOval {v : ℂ} (h : v ∈ outsideOval) : v ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨h, -⟩ <;> simp at h <;> norm_num at h

/-- The neighbourhood in which the push has its formula. -/
theorem ovalPush_eq {v : ℂ} (h : ‖v‖ < 2) : ovalPush v = (pushRadius v / ‖v‖) • v := by
  rw [ovalPush]
  split_ifs with h1
  · have h2 : 1 ≤ 16 * ovalQ v - 1 := by linarith [lt_ovalQ h1.le h]
    have hne : ‖v‖ ≠ 0 := by linarith
    simp [pushRadius, smoothTransition.one_of_one_le h2, hne]
  · rfl

/-- The new radius is positive off the oval. -/
theorem pushRadius_pos {v : ℂ} (h : 1 / 2 < ‖v‖) (hQ : 0 < ovalQ v) : 0 < pushRadius v := by
  have h0 : 0 < √(ovalQ v) := sqrt_pos.2 hQ
  exact convex_Ioi (0 : ℝ) (show ‖v‖ ∈ Ioi (0 : ℝ) from (by linarith : (0 : ℝ) < ‖v‖))
    (mem_Ioi.2 h0) (smoothTransition.nonneg (16 * ovalQ v - 1))
    (sub_nonneg.2 (smoothTransition.le_one _))
    (add_sub_cancel _ _) |>.trans_eq (by simp [pushRadius])

/-- A point outside the oval within the radius two. -/
theorem mem_outsideOval_of_lt_two {v : ℂ} (h : v ∈ outsideOval) (h2 : ‖v‖ < 2) :
    1 / 2 < ‖v‖ ∧ 0 < ovalQ v := by
  rcases h with h | h
  · exact ⟨by linarith, by linarith [lt_ovalQ h.le h2]⟩
  · exact h

/-- The push is smooth outside the oval. -/
theorem contDiffOn_ovalPush : ContDiffOn ℝ ∞ ovalPush outsideOval := fun v hv => by
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (5 / 4) ‖v‖ with h | h
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with u hu
    rw [ovalPush, if_pos hu]
    rfl
  · obtain ⟨h1, hQ⟩ := mem_outsideOval_of_lt_two hv (by linarith)
    have hn : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) v :=
      contDiffAt_norm ℝ (ne_zero_of_mem_outsideOval hv)
    have hσ : ContDiffAt ℝ ∞ (fun u => smoothTransition (16 * ovalQ u - 1)) v :=
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_ovalQ).sub contDiff_const)).contDiffAt
    refine ((((hσ.mul hn).add (((contDiffAt_const (c := (1 : ℝ))).sub hσ).mul
      (contDiff_ovalQ.contDiffAt.sqrt hQ.ne'))).div hn
      (by simpa using ne_zero_of_mem_outsideOval hv)).smul contDiffAt_id).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖v‖ < 2 by linarith)] with u hu
    exact ovalPush_eq hu

/-- Outside the oval the push scales positively. -/
theorem exists_ovalPush_eq_smul {v : ℂ} (hv : v ∈ outsideOval) :
    ∃ a : ℝ, 0 < a ∧ ovalPush v = a • v := by
  rcases lt_or_ge (5 / 4) ‖v‖ with h | h
  · exact ⟨1, one_pos, by rw [ovalPush, if_pos h, one_smul]⟩
  · obtain ⟨h1, hQ⟩ := mem_outsideOval_of_lt_two hv (by linarith)
    exact ⟨_, div_pos (pushRadius_pos h1 hQ) (by linarith), ovalPush_eq (by linarith)⟩

/-- Rays stay outside the oval. -/
theorem smul_mem_outsideOval {v : ℂ} (hv : v ∈ outsideOval) {t : ℝ} (ht : 1 ≤ t) :
    t • v ∈ outsideOval := by
  have hn : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  rcases lt_or_ge (5 / 4) (t * ‖v‖) with h | h
  · exact .inl (hn ▸ h)
  · have hv2 : ‖v‖ < 2 := by nlinarith [norm_nonneg v]
    obtain ⟨h1, hQ⟩ := mem_outsideOval_of_lt_two hv hv2
    have hm : StrictMonoOn (fun s : ℝ => ovalQ (s • v)) (Icc 1 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 t)
        (fun s _ => (hasDerivAt_ovalQ_smul v s).continuousAt.continuousWithinAt) fun s hs => by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_ovalQ_smul v s).deriv]
          exact deriv_ovalQ_smul_pos (ne_zero_of_mem_outsideOval hv) (by linarith [hs.1])
            (by nlinarith [hs.2, norm_nonneg v])
    refine .inr ⟨by rw [hn]; nlinarith, ?_⟩
    have := hm.monotoneOn (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    simp only [one_smul] at this
    linarith

/-- Along a ray the new radius rises with nonzero slope. -/
theorem exists_hasDerivAt_ovalPush {v : ℂ} (hv : v ∈ outsideOval) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t : ℝ => ovalPush (t • v)) (d • v) 1 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 (ne_zero_of_mem_outsideOval hv)
  rcases lt_or_ge (5 / 4) ‖v‖ with h | h
  · refine ⟨1, one_pos, ?_⟩
    refine ((hasDerivAt_id' (1 : ℝ)).smul_const v).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => ‖t • v‖) 1 := by fun_prop
    filter_upwards [hc.eventually (eventually_gt_nhds
      (show 5 / 4 < ‖(1 : ℝ) • v‖ by rwa [one_smul]))] with s hs
    rw [ovalPush, if_pos hs]
  obtain ⟨h1, hQ⟩ := mem_outsideOval_of_lt_two hv (by linarith)
  set q := ovalQ v with hq
  set D := 2 * 1 * ‖v‖ ^ 2 - 1 ^ 2 * v.re ^ 3
  have hD : 0 < D := deriv_ovalQ_smul_pos (ne_zero_of_mem_outsideOval hv) one_pos (by linarith)
  have hq' : HasDerivAt (fun t : ℝ => ovalQ (t • v)) D 1 := hasDerivAt_ovalQ_smul v 1
  set s := deriv smoothTransition (16 * q - 1)
  set b := smoothTransition (16 * q - 1) with hb
  have hσ : HasDerivAt (fun t : ℝ => smoothTransition (16 * ovalQ (t • v) - 1)) (s * (16 * D)) 1 :=
    HasDerivAt.comp_of_eq (1 : ℝ)
      (smoothTransition.contDiffAt.differentiableAt (n := 1) one_ne_zero).hasDerivAt
      ((hq'.const_mul 16).sub_const 1) (by simp [hq])
  have hsq : HasDerivAt (fun t : ℝ => √(ovalQ (t • v))) (1 / (2 * √q) * D) 1 :=
    HasDerivAt.comp_of_eq (1 : ℝ) (Real.hasDerivAt_sqrt hQ.ne') hq' (by simp [hq])
  have hR := ((hσ.mul ((hasDerivAt_id' (1 : ℝ)).mul_const ‖v‖)).add
    ((hσ.const_sub 1).mul hsq)).div_const ‖v‖
  refine ⟨(b * ‖v‖ + (1 - b) * (1 / (2 * √q) * D) + s * (16 * D) * (‖v‖ - √q)) / ‖v‖, ?_, ?_⟩
  · have hs : 0 ≤ s := smoothTransition.monotone.deriv_nonneg
    have hqle : √q ≤ ‖v‖ := by
      rw [sqrt_le_left hn.le, hq, ovalQ]
      have : -(v.re ^ 3) ≤ ‖v‖ ^ 3 := by
        calc -(v.re ^ 3) ≤ |v.re ^ 3| := neg_le_abs _
          _ = |v.re| ^ 3 := abs_pow _ _
          _ ≤ ‖v‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm v) 3
      nlinarith [pow_le_pow_left₀ hn.le h 3]
    have h3 : 0 < 1 / (2 * √q) * D := mul_pos (one_div_pos.2 (by positivity)) hD
    have h4 : 0 < b * ‖v‖ + (1 - b) * (1 / (2 * √q) * D) :=
      convex_Ioi (0 : ℝ) (mem_Ioi.2 hn) (mem_Ioi.2 h3)
        (smoothTransition.nonneg (16 * q - 1))
        (sub_nonneg.2 (smoothTransition.le_one _)) (add_sub_cancel _ _) |>.trans_eq (by simp [hb])
    exact div_pos (by nlinarith [mul_nonneg (mul_nonneg hs hD.le) (sub_nonneg.2 hqle)]) hn
  · refine (HasDerivAt.congr_of_eventuallyEq (hR.smul_const v) ?_).congr_deriv ?_
    · have hc : ContinuousAt (fun t : ℝ => ‖t • v‖) 1 := by fun_prop
      filter_upwards [hc.eventually (eventually_lt_nhds
          (show ‖(1 : ℝ) • v‖ < 2 by rw [one_smul]; linarith)),
        eventually_gt_nhds (one_pos (α := ℝ))] with t ht ht0
      rw [ovalPush_eq ht]
      simp only [pushRadius, norm_smul, Real.norm_of_nonneg ht0.le, smul_smul, Pi.add_apply,
        Pi.mul_apply]
      congr 1
      field_simp
    · congr 1
      simp only [one_smul, ← hq, ← hb]
      ring

/-- The push preserves the orientation of the plane. -/
theorem det_fderiv_ovalPush_pos {v : ℂ} (hv : v ∈ outsideOval) :
    0 < LinearMap.det (fderiv ℝ ovalPush v : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨d, hd, hray⟩ := exists_hasDerivAt_ovalPush hv
  obtain ⟨a, ha, hav⟩ := exists_ovalPush_eq_smul hv
  have hP : HasFDerivAt ovalPush (fderiv ℝ ovalPush v) v :=
    ((contDiffOn_ovalPush.contDiffAt (isOpen_outsideOval.mem_nhds hv)).differentiableAt
      (by simp)).hasFDerivAt
  set L := fderiv ℝ ovalPush v
  have h1 : L v = d • v := by
    have hl : HasDerivAt (fun t : ℝ => t • v) v 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const v
    exact (hP.comp_hasDerivAt_of_eq (1 : ℝ) hl (one_smul ℝ v).symm).unique hray
  -- the angle is kept
  have h2 : ∀ x, (starRingEnd ℂ v * L x).im = a * (starRingEnd ℂ v * x).im := fun x => by
    have hzero : (fun u => (starRingEnd ℂ u * ovalPush u).im) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_outsideOval.mem_nhds hv] with u hu
      obtain ⟨b, -, hb⟩ := exists_ovalPush_eq_smul hu
      rw [hb]
      simp
      ring
    have hline : HasDerivAt (fun t : ℝ => v + t • x) x 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add v
    have hp : HasDerivAt (fun t : ℝ => ovalPush (v + t • x)) (L x) 0 :=
      hP.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (v + t • x)) (starRingEnd ℂ x) 0 :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.mul hp)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        ?_)
    rotate_left
    · have ht : Tendsto (fun t : ℝ => v + t • x) (𝓝 0) (𝓝 v) := by
        simpa using hline.continuousAt.tendsto
      exact ht.eventually hzero
    simp only [zero_smul, add_zero, hav, Complex.imCLM_apply, Complex.add_im] at h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] at h ⊢
    linarith
  have h3 := h2 1
  have h4 := h2 Complex.I
  have h5 : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  rw [h1] at h5
  have h5r := congrArg Complex.re h5
  have h5i := congrArg Complex.im h5
  simp [Complex.mul_im] at h3 h4 h5r h5i
  have hn : 0 < v.re ^ 2 + v.im ^ 2 := by
    have := norm_pos_iff.2 (ne_zero_of_mem_outsideOval hv)
    have e : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith
  rw [det_planeMap]
  simp only [ContinuousLinearMap.coe_coe]
  refine lt_of_mul_lt_mul_left (a := v.re ^ 2 + v.im ^ 2) ?_ hn.le
  rw [mul_zero]
  calc 0 < d * a * (v.re ^ 2 + v.im ^ 2) := by positivity
    _ = (v.re ^ 2 + v.im ^ 2) * ((L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im) := by
      grobner

/-- The push is injective outside the oval. -/
theorem injOn_ovalPush : InjOn ovalPush outsideOval := by
  -- along a ray the radius rises
  have key : ∀ v ∈ outsideOval, ∀ t : ℝ, 1 < t → ovalPush v ≠ ovalPush (t • v) := by
    intro v hv t ht he
    set f : ℝ → ℝ := fun s => (starRingEnd ℂ v * ovalPush (s • v)).re
    have hm : StrictMonoOn f (Icc 1 t) := by
      have hd : ∀ s ∈ Icc 1 t, ∃ d > 0, HasDerivAt f d s := fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le one_pos hs.1
        obtain ⟨d, hd, h⟩ := exists_hasDerivAt_ovalPush (smul_mem_outsideOval hv hs.1)
        have hl : HasDerivAt (fun r : ℝ => r / s) (1 / s) s := (hasDerivAt_id' s).div_const s
        have h' : HasDerivAt (fun r : ℝ => ovalPush (r • v)) ((1 / s) • d • s • v) s := by
          refine (h.scomp_of_eq s hl (div_self hs0.ne').symm).congr_of_eventuallyEq
            (.of_forall fun r => ?_)
          rw [Function.comp_apply, smul_smul, div_mul_cancel₀ _ hs0.ne']
        refine ⟨d * ‖v‖ ^ 2,
          mul_pos hd (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_outsideOval hv)) 2), ?_⟩
        refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          (h'.const_mul (starRingEnd ℂ v)))).congr_deriv ?_
        simp [Complex.sq_norm, Complex.normSq_apply]
        field_simp
      exact strictMonoOn_of_deriv_pos (convex_Icc 1 t)
        (fun s hs => (hd s hs).choose_spec.2.continuousAt.continuousWithinAt)
        fun s hs => by
          obtain ⟨d, hd', h⟩ := hd s (interior_subset hs)
          rw [h.deriv]
          exact hd'
    have := hm (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht
    simp [f, he] at this
  intro u hu v hv he
  obtain ⟨a, ha, hau⟩ := exists_ovalPush_eq_smul hu
  obtain ⟨b, hb, hbv⟩ := exists_ovalPush_eq_smul hv
  have huv : u = (b / a) • v := by
    rw [div_eq_inv_mul, mul_smul, ← hbv, ← he, hau, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rcases lt_trichotomy (b / a) 1 with h | h | h
  · have hc : 0 < b / a := div_pos hb ha
    have hvu : v = (b / a)⁻¹ • u := by rw [huv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact absurd (he.trans (congrArg ovalPush hvu)) (key u hu _ (one_lt_inv_iff₀.2 ⟨hc, h⟩))
  · rw [huv, h, one_smul]
  · exact absurd (he.symm.trans (congrArg ovalPush huv)) (key v hv _ h)

/-- The push fills the punctured plane. -/
theorem image_ovalPush : ovalPush '' outsideOval = {0}ᶜ := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, hav⟩ := exists_ovalPush_eq_smul hv
    rw [hav]
    exact smul_ne_zero ha.ne' (ne_zero_of_mem_outsideOval hv)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rcases lt_or_ge (5 / 4) ‖z‖ with h | h
  · exact ⟨z, .inl h, by rw [ovalPush, if_pos h]⟩
  set e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by simp [e, hn.ne']
  have hte : ∀ t : ℝ, 0 ≤ t → ‖t • e‖ = t := fun t ht => by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]
  have hQc : Continuous fun t : ℝ => ovalQ (t • e) :=
    contDiff_ovalQ.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 5 / 4 by norm_num)
    hQc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
      ⟨(ovalQ_neg (by rw [hte _ (by norm_num)])).le,
        (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1 / 8)
          (lt_ovalQ (v := (5 / 4 : ℝ) • e) (by rw [hte _ (by norm_num)])
            (by rw [hte _ (by norm_num)]; norm_num))))⟩)
  have hr2 : 1 / 2 < r := lt_of_le_of_ne hr.1 fun h' => by
    rw [← h'] at hr0
    exact (ovalQ_neg (v := (1 / 2 : ℝ) • e) (by rw [hte _ (by norm_num)])).ne hr0
  have hRc : Continuous fun t : ℝ => pushRadius (t • e) := by
    have hσ : Continuous fun t : ℝ => smoothTransition (16 * ovalQ (t • e) - 1) :=
      smoothTransition.continuous.comp ((hQc.const_mul 16).sub continuous_const)
    exact (hσ.mul (continuous_id.smul continuous_const).norm).add
      ((continuous_const.sub hσ).mul (continuous_sqrt.comp hQc))
  have hend : pushRadius ((5 / 4 : ℝ) • e) = 5 / 4 := by
    have := lt_ovalQ (v := (5 / 4 : ℝ) • e) (by rw [hte _ (by norm_num)])
      (by rw [hte _ (by norm_num)]; norm_num)
    rw [pushRadius, smoothTransition.one_of_one_le (by linarith), hte _ (by norm_num)]
    ring
  have hstart : pushRadius (r • e) = 0 := by
    have hr0' : ovalQ (r • e) = 0 := hr0
    rw [pushRadius, hr0', smoothTransition.zero_of_nonpos (show 16 * (0 : ℝ) - 1 ≤ 0 by norm_num),
      sqrt_zero]
    ring
  obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc hr.2 hRc.continuousOn
    (show ‖z‖ ∈ Icc _ _ from ⟨hstart.le.trans hn.le, h.trans hend.ge⟩)
  have htr : r < t := lt_of_le_of_ne ht.1 fun h' => by
    rw [← h'] at hRt
    exact hn.ne (hstart.symm.trans hRt)
  have hQ : 0 < ovalQ (t • e) := by
    have hm : StrictMonoOn (fun s : ℝ => ovalQ (s • e)) (Icc r t) :=
      strictMonoOn_of_deriv_pos (convex_Icc r t) hQc.continuousOn fun s hs => by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_ovalQ_smul e s).deriv]
        exact deriv_ovalQ_smul_pos (norm_ne_zero_iff.1 (by rw [he]; norm_num))
          (by linarith [hs.1]) (by rw [he]; linarith [hs.2, ht.2])
    have := hm (left_mem_Icc.2 htr.le) (right_mem_Icc.2 htr.le) htr
    exact hr0.symm.trans_lt this
  refine ⟨t • e, .inr ⟨by rw [hte _ (by linarith)]; linarith, hQ⟩, ?_⟩
  rw [ovalPush_eq (by rw [hte _ (by linarith)]; linarith [ht.2]),
    show pushRadius (t • e) = ‖z‖ from hRt, hte _ (by linarith)]
  simp only [e, smul_smul]
  rw [show ‖z‖ / t * (t * ‖z‖⁻¹) = 1 by field_simp [(by linarith : (t : ℝ) ≠ 0)], one_smul]

/-! ### The oval -/

/-- The radius over the angle `θ` and the squared length `Q`. -/
def ovalRad (θ Q : ℝ) : ℝ :=
  Classical.epsilon fun t => (1 / 2 < t ∧ t < 5 / 4) ∧
    ovalQ (t • Complex.exp ((θ : ℂ) * Complex.I)) = Q

/-- Over a short length the radius lies between one half and five quarters. -/
theorem ovalRad_spec (θ : ℝ) {Q : ℝ} (h0 : -(1 / 8) < Q) (h1 : Q < 1 / 8) :
    (1 / 2 < ovalRad θ Q ∧ ovalRad θ Q < 5 / 4) ∧
      ovalQ (ovalRad θ Q • Complex.exp ((θ : ℂ) * Complex.I)) = Q := by
  set e := Complex.exp ((θ : ℂ) * Complex.I)
  refine Classical.epsilon_spec (p := fun t => (1 / 2 < t ∧ t < 5 / 4) ∧ ovalQ (t • e) = Q) ?_
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hte : ∀ t : ℝ, 0 ≤ t → ‖t • e‖ = t := fun t ht => by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]
  have hlo : ovalQ ((1 / 2 : ℝ) • e) ≤ -(1 / 8) := by
    have h3 : -(((1 / 2 : ℝ) • e).re ^ 3) ≤ (1 / 2) ^ 3 := by
      calc -(((1 / 2 : ℝ) • e).re ^ 3) ≤ |((1 / 2 : ℝ) • e).re ^ 3| := neg_le_abs _
        _ = |((1 / 2 : ℝ) • e).re| ^ 3 := abs_pow _ _
        _ ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_re_le_norm _).trans_eq (hte _ (by norm_num))) 3
    rw [ovalQ, hte _ (by norm_num)]
    linarith
  have hhi := lt_ovalQ (v := (5 / 4 : ℝ) • e) (by rw [hte _ (by norm_num)])
    (by rw [hte _ (by norm_num)]; norm_num)
  obtain ⟨t, ht, e'⟩ := intermediate_value_Ioo (show (1 / 2 : ℝ) ≤ 5 / 4 by norm_num)
    (f := fun t : ℝ => ovalQ (t • e))
    (fun t _ => (hasDerivAt_ovalQ_smul e t).continuousAt.continuousWithinAt)
    (show Q ∈ Ioo _ _ from ⟨lt_of_le_of_lt hlo h0, by linarith⟩)
  exact ⟨t, ht, e'⟩

/-- The radius is the only one below two. -/
theorem eq_ovalRad {θ Q t : ℝ} (h0 : -(1 / 8) < Q) (h1 : Q < 1 / 8) (ht : 0 < t) (ht2 : t < 2)
    (h : ovalQ (t • Complex.exp ((θ : ℂ) * Complex.I)) = Q) : t = ovalRad θ Q := by
  obtain ⟨⟨hs1, hs2⟩, hs⟩ := ovalRad_spec θ h0 h1
  set e := Complex.exp ((θ : ℂ) * Complex.I)
  have hm : StrictMonoOn (fun t : ℝ => ovalQ (t • e)) (Ioo 0 2) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 2)
      (fun t _ => (hasDerivAt_ovalQ_smul e t).continuousAt.continuousWithinAt) fun s hs => by
        rw [interior_Ioo] at hs
        rw [(hasDerivAt_ovalQ_smul e s).deriv]
        exact deriv_ovalQ_smul_pos (Complex.exp_ne_zero _) hs.1
          (by rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs.2)
  exact hm.injOn ⟨ht, ht2⟩ ⟨by linarith, by linarith⟩ (h.trans hs.symm)

/-- The radius has the period `2π`. -/
theorem ovalRad_add_two_pi (θ Q : ℝ) : ovalRad (θ + 2 * π) Q = ovalRad θ Q := by
  have e : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [ovalRad, e]

/-- The radius is smooth. -/
theorem contDiffAt_ovalRad {z : ℝ × ℝ} (h0 : -(1 / 8) < z.2) (h1 : z.2 < 1 / 8) :
    ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => ovalRad v.1 v.2) z := by
  obtain ⟨⟨hs1, hs2⟩, hs⟩ := ovalRad_spec z.1 h0 h1
  have hG : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ =>
      ovalQ (v.2 • Complex.exp ((v.1.1 : ℂ) * Complex.I)) - v.1.2 :=
    (ContDiff.comp (f := fun v : (ℝ × ℝ) × ℝ => v.2 • Complex.exp ((v.1.1 : ℂ) * Complex.I))
      contDiff_ovalQ (contDiff_snd.smul (((Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.comp contDiff_fst)).mul contDiff_const).cexp))).sub
      (contDiff_snd.comp contDiff_fst)
  have hd : HasDerivAt
      (fun r : ℝ => ovalQ (r • Complex.exp ((z.1 : ℂ) * Complex.I)) - z.2)
      (2 * ovalRad z.1 z.2 * ‖Complex.exp ((z.1 : ℂ) * Complex.I)‖ ^ 2 -
        ovalRad z.1 z.2 ^ 2 * (Complex.exp ((z.1 : ℂ) * Complex.I)).re ^ 3)
      (ovalRad z.1 z.2) := (hasDerivAt_ovalQ_smul _ _).sub_const _
  refine contDiffAt_of_solution hG hd (deriv_ovalQ_smul_pos (Complex.exp_ne_zero _) (by linarith)
      (by rw [Complex.norm_exp_ofReal_mul_I, mul_one]; linarith)).ne' (sub_eq_zero.2 hs)
    (U := {v | (-(1 / 8) < v.1.2 ∧ v.1.2 < 1 / 8) ∧ 0 < v.2 ∧ v.2 < 2})
    ((((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const)).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))).mem_nhds
      ⟨⟨h0, h1⟩, show 0 < ovalRad z.1 z.2 by linarith, show ovalRad z.1 z.2 < 2 by linarith⟩)
    fun v hv h => (eq_ovalRad hv.1.1 hv.1.2 hv.2.1 hv.2.2 (sub_eq_zero.1 h)).symm

/-- Just outside the oval the push has the root of the squared length as its radius. -/
theorem ovalPush_ovalRad (θ : ℝ) {Q : ℝ} (h0 : 0 < Q) (h1 : Q ≤ 1 / 16) :
    ovalRad θ Q • Complex.exp ((θ : ℂ) * Complex.I) ∈ outsideOval ∧
      ovalPush (ovalRad θ Q • Complex.exp ((θ : ℂ) * Complex.I)) =
        √Q • Complex.exp ((θ : ℂ) * Complex.I) := by
  obtain ⟨⟨hs1, hs2⟩, hs⟩ := ovalRad_spec θ (show -(1 / 8) < Q by linarith)
    (show Q < 1 / 8 by linarith)
  have hn : ‖ovalRad θ Q • Complex.exp ((θ : ℂ) * Complex.I)‖ = ovalRad θ Q := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨.inr ⟨hn.symm ▸ hs1, hs.symm ▸ h0⟩, ?_⟩
  rw [ovalPush_eq (by rw [hn]; linarith), pushRadius, hs,
    smoothTransition.zero_of_nonpos (show 16 * Q - 1 ≤ 0 by linarith), hn, smul_smul]
  congr 1
  field_simp [(by linarith : ovalRad θ Q ≠ 0)]
  ring

end HandleCalculus

end
