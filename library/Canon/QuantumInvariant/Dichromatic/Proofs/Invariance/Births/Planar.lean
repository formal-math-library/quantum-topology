/-
Narrowed planar tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box

/-!
# Narrowed planar tubes

The normal plane of a tube is narrowed into the unit disc by an isotopy that fixes the zero vector
and its tangent plane, so the framed core is kept.  The planar tube narrowed in this way and moved
by a homothety is an immersed, periodic family of circles in the domain of a born unknot.

## Main results

* `HandleCalculus.Cerf.exists_narrowing`
* `HandleCalculus.Cerf.planarTube_eq_imp`
* `HandleCalculus.Cerf.injective_fderiv_planarTube`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The normal plane narrows into the open unit disc, keeping the tangent plane at zero. -/
theorem exists_narrowing :
    ∃ g : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry g) ∧ (∀ a, Injective (g a)) ∧
      (∀ a w, Injective (fderiv ℝ (g a) w)) ∧ (∀ a, a ≤ 0 → g a = id) ∧
      (∀ a, 1 ≤ a → g a = squash) ∧ (∀ a, g a 0 = 0) ∧
      ∀ a, HasFDerivAt (g a) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  set σ := Real.smoothTransition
  let g : ℝ → ℂ → ℂ := fun a w => (Real.sqrt (1 + σ a * ‖w‖ ^ 2))⁻¹ • w
  have hpos : ∀ a (w : ℂ), 0 < 1 + σ a * ‖w‖ ^ 2 := fun a w => by
    have := mul_nonneg (Real.smoothTransition.nonneg a) (sq_nonneg ‖w‖)
    linarith
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    (((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_norm_sq ℝ).comp contDiff_snd))).sqrt fun q => (hpos q.1 q.2).ne').inv
        fun q => (Real.sqrt_pos.2 (hpos q.1 q.2)).ne').smul contDiff_snd
  -- narrowing is shrinking of an enlarged plane
  let l : ℝ → ℝ := fun a => (Real.sqrt (1 + σ a))⁻¹
  have hl : ∀ a, 0 < l a ∧ l a ≤ 1 := fun a =>
    ⟨inv_pos.2 (Real.sqrt_pos.2 (by linarith [Real.smoothTransition.nonneg a])),
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.smoothTransition.nonneg a]))⟩
  have heq : ∀ a, g a = shrinkDisc (l a) ∘ fun w => (l a)⁻¹ • w := fun a => funext fun w => by
    have h1 : 0 < 1 + σ a := by linarith [Real.smoothTransition.nonneg a]
    have h2 : (l a) ^ 2 = (1 + σ a)⁻¹ := by simp only [l, inv_pow, Real.sq_sqrt h1.le]
    have h3 : (1 - l a ^ 2) * ‖(l a)⁻¹ • w‖ ^ 2 = σ a * ‖w‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        show ((l a)⁻¹) ^ 2 = (l a ^ 2)⁻¹ from inv_pow _ _, h2]
      field_simp
      ring
    show g a w = shrinkDisc (l a) ((l a)⁻¹ • w)
    rw [shrinkDisc, h3, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (hl a).1.ne', one_div]
  refine ⟨g, hg, fun a => ?_, fun a w => ?_, fun a ha => ?_, fun a ha => ?_, fun a => ?_,
    fun a => ?_⟩
  · rw [heq]
    exact (shrinkDisc_injective (hl a).1 (hl a).2).comp
      (smul_right_injective ℂ (inv_ne_zero (hl a).1.ne'))
  · have hd := (contDiff_shrinkDisc (hl a).1.le (hl a).2).differentiable (by simp)
    have hm : HasFDerivAt (fun v : ℂ => (l a)⁻¹ • v) ((l a)⁻¹ • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).const_smul (l a)⁻¹
    rw [heq, ((hd _).hasFDerivAt.comp w hm).fderiv, ContinuousLinearMap.coe_comp]
    exact (fderiv_shrinkDisc_injective (hl a).1 (hl a).2 _).comp
      (smul_right_injective ℂ (inv_ne_zero (hl a).1.ne'))
  · funext w
    simp [g, σ, Real.smoothTransition.zero_of_nonpos ha]
  · funext w
    simp [g, σ, squash, Real.smoothTransition.one_of_one_le ha]
  · simp [g]
  · have hf : DifferentiableAt ℝ (fun w : ℂ => (Real.sqrt (1 + σ a * ‖w‖ ^ 2))⁻¹) 0 := by
      refine (((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt
        fun w => (hpos a w).ne').inv fun w => (Real.sqrt_pos.2 (hpos a w)).ne').differentiable
          (n := ∞) (by simp) 0
    have h := hf.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp

/-- The planar tube is smooth. -/
theorem contDiff_planarTube : ContDiff ℝ ∞ fun q : ℝ × ℂ => planarTube q.1 q.2 := by
  simp only [planarTube, Circle.coe_exp]
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((1 + q.2.re / 8 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.add ((reCLM.contDiff.comp contDiff_snd).div_const 8))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * I) :=
    ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact (h1.mul h2).prodMk ((imCLM.contDiff.comp contDiff_snd).div_const 8)

/-- Short normal vectors keep the planar tube in the domain of a born unknot. -/
theorem planarTube_mem_unknotDomain {w : ℂ} (hw : ‖w‖ ≤ 1) (s : ℝ) :
    planarTube s w ∈ unknotDomain := by
  have h1 := abs_le.1 ((abs_re_le_norm w).trans hw)
  have h2 := abs_le.1 ((abs_im_le_norm w).trans hw)
  refine ⟨?_, abs_lt.2 ⟨?_, ?_⟩⟩
  · show ‖((1 + w.re / 8 : ℝ) : ℂ) * (Circle.exp s : ℂ)‖ < 4
    rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · show -1 < w.im / 8
    linarith
  · show w.im / 8 < 1
    linarith

/-- The planar tube is injective up to the period where its radius is positive. -/
theorem planarTube_eq_imp_of_re {s t : ℝ} {w w' : ℂ} (hw : -8 < w.re) (hw' : -8 < w'.re)
    (h : planarTube s w = planarTube t w') :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [planarTube] at h1 h2
  have hn := congrArg (fun z : ℂ => ‖z‖) h1
  have hpos : 0 < 1 + w.re / 8 := by linarith
  have hpos' : 0 < 1 + w'.re / 8 := by linarith
  simp only [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos hpos, abs_of_pos hpos'] at hn
  refine ⟨Complex.ext (by linarith) (by linarith), ?_⟩
  have hre : w.re = w'.re := by linarith
  rw [hre] at h1
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext
    (mul_left_cancel₀ (ofReal_ne_zero.2 hpos'.ne') h1))
  exact ⟨k, by linarith⟩

/-- The planar tube over short normal vectors is injective up to the period. -/
theorem planarTube_eq_imp {s t : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : planarTube s w = planarTube t w') :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  planarTube_eq_imp_of_re (by linarith [(abs_le.1 ((abs_re_le_norm w).trans hw)).1])
    (by linarith [(abs_le.1 ((abs_re_le_norm w').trans hw')).1]) h

/-- The planar tube is immersed where its radius is positive. -/
theorem injective_fderiv_planarTube_of_re {s : ℝ} {w : ℂ} (hw : -8 < w.re) :
    Injective (fderiv ℝ (fun q : ℝ × ℂ => planarTube q.1 q.2) (s, w)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hline : HasDerivAt (fun r : ℝ => ((s, w) : ℝ × ℂ) + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((s, w) : ℝ × ℂ)
  have h := (contDiff_planarTube.differentiable (by simp) (s, w)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  rw [hv] at h
  have hre : HasDerivAt (fun r : ℝ => ((1 + (w + r • v.2).re / 8 : ℝ) : ℂ))
      ((v.2.re / 8 : ℝ) : ℂ) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add w.re).div_const 8).const_add 1
    simpa using this.ofReal_comp
  have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((s + r * v.1 : ℝ) : ℂ) * I))
      (Complex.exp ((s : ℂ) * I) * ((v.1 : ℂ) * I)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add s).ofReal_comp.mul_const I
    simpa using this.cexp
  have him : HasDerivAt (fun r : ℝ => (w + r • v.2).im / 8) (v.2.im / 8) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add w.im).div_const 8
  have e := h.unique (((hre.mul hexp).prodMk him).congr_of_eventuallyEq
    (Eventually.of_forall fun r => by simp [planarTube, Circle.coe_exp]))
  have e1 := (congrArg Prod.fst e).symm
  have e2 := (congrArg Prod.snd e).symm
  simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, zero_mul] at e1 e2
  have hne : Complex.exp ((s : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have e3 : ((v.2.re / 8 : ℝ) : ℂ) + ((1 + w.re / 8 : ℝ) : ℂ) * ((v.1 : ℂ) * I) = 0 := by
    refine mul_left_cancel₀ hne ?_
    rw [mul_zero]
    linear_combination e1
  have hr := congrArg Complex.re e3
  have hi := congrArg Complex.im e3
  simp at hr hi
  have hc : 1 + w.re / 8 ≠ 0 := by
    intro h0
    linarith
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · exact (hi.resolve_left hc)
  · simpa using hr
  · simpa using e2

/-- The planar tube is immersed over short normal vectors. -/
theorem injective_fderiv_planarTube {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Injective (fderiv ℝ (fun q : ℝ × ℂ => planarTube q.1 q.2) (s, w)) :=
  injective_fderiv_planarTube_of_re (by linarith [(abs_le.1 ((abs_re_le_norm w).trans hw)).1])

end HandleCalculus.Cerf

end
