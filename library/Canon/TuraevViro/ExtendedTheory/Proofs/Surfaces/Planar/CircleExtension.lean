/-
A circle homeomorphism extended over the disc, regular inside.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Mollify
import Canon.Lemmas.Topology.TorusUntwist
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending a homeomorphism of the circle over the disc

In logarithmic coordinates `ρ exp (t I)` the height `1 - ρ` is the radius over which an increasing
lift of the homeomorphism is averaged; near the centre the extension is the identity.

## Main results

* `TuraevViro.Surfaces.exists_circleExtension`: the extension, with invertible derivative inside.
-/

open Function Set Filter Complex
open scoped Real Topology ComplexConjugate

noncomputable section

namespace TuraevViro.Surfaces

variable {H : ℝ → ℝ}

/-- The angle of the extension at radius `ρ`. -/
def extensionAngle (H : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (3 * ρ - 1)) * t +
    Real.smoothTransition (3 * ρ - 1) * mollify H (1 - ρ) t

/-- The extension in logarithmic coordinates. -/
def logExtension (H : ℝ → ℝ) (w : ℂ) : ℂ := w.re + extensionAngle H (Real.exp w.re) w.im * I

theorem strictMono_extensionAngle (hH : Continuous H) (hm : StrictMono H) (ρ : ℝ) :
    StrictMono (extensionAngle H ρ) := fun s t hst => by
  have h1 := Real.smoothTransition.le_one (3 * ρ - 1)
  have h0 := Real.smoothTransition.nonneg (3 * ρ - 1)
  have hmo := strictMono_mollify hH hm (1 - ρ) hst
  simp only [extensionAngle]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_le_mul_of_nonneg_left hst.le (sub_nonneg.2 h1), mul_lt_mul_of_pos_left hmo h]

theorem extensionAngle_add_period (hH : Continuous H)
    (hp : ∀ (t : ℝ) (k : ℤ), H (t + k * (2 * π)) = H t + k * (2 * π)) (ρ t : ℝ) (k : ℤ) :
    extensionAngle H ρ (t + k * (2 * π)) = extensionAngle H ρ t + k * (2 * π) := by
  simp only [extensionAngle, mollify_add_period hH (fun u => hp u k)]
  ring

theorem continuous_logExtension (hH : Continuous H) : Continuous (logExtension H) := by
  have := continuous_mollify hH
  simp only [uncurry_def] at this
  have hg : Continuous fun w : ℂ => mollify H (1 - Real.exp w.re) w.im :=
    this.comp (f := fun w : ℂ => (1 - Real.exp w.re, w.im)) (by fun_prop)
  unfold logExtension extensionAngle
  fun_prop

theorem logExtension_add_period (hH : Continuous H)
    (hp : ∀ (t : ℝ) (k : ℤ), H (t + k * (2 * π)) = H t + k * (2 * π)) (w : ℂ) (k : ℤ) :
    logExtension H (w + k * (2 * π * I)) = logExtension H w + k * (2 * π * I) := by
  simp only [logExtension, add_re, mul_re, intCast_re, intCast_im, add_im, mul_im]
  simp [extensionAngle_add_period hH hp]
  ring

/-- Inside, the extension in logarithmic coordinates has positive Jacobian. -/
theorem exists_hasFDerivAt_logExtension (hH : Continuous H) (hm : StrictMono H) {w : ℂ}
    (hw : w.re < 0) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (logExtension H) L w ∧ 0 < L.det := by
  have hρ : 0 < 1 - Real.exp w.re := by linarith [Real.exp_lt_one_iff.2 hw]
  obtain ⟨D, hD, hC, hd⟩ := mollify_regular hH hm (s := w.im) hρ
  set χ := Real.smoothTransition (3 * Real.exp w.re - 1) with hχ
  have hg : DifferentiableAt ℝ (fun z : ℂ => mollify H (1 - Real.exp z.re) z.im) w :=
    (hC.differentiableAt one_ne_zero).comp w (f := fun z : ℂ => (1 - Real.exp z.re, z.im))
      ((differentiableAt_const _).sub (Complex.reCLM.differentiableAt.exp) |>.prodMk
        Complex.imCLM.differentiableAt)
  have hχd : DifferentiableAt ℝ (fun z : ℂ => Real.smoothTransition (3 * Real.exp z.re - 1)) w :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.comp w
      (((Complex.reCLM.differentiableAt.exp).const_mul 3).sub_const 1)
  let ψ : ℂ → ℝ := fun z => extensionAngle H (Real.exp z.re) z.im
  have hψ : DifferentiableAt ℝ ψ w :=
    (((differentiableAt_const _).sub hχd).mul Complex.imCLM.differentiableAt).add (hχd.mul hg)
  set φ := fderiv ℝ ψ w
  have hline : HasDerivAt (fun t : ℝ => w + t * I) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add w
  have hφI : φ I = (1 - χ) + χ * D := by
    have e : (fun t : ℝ => ψ (w + t * I)) = fun t =>
        (1 - χ) * (w.im + t) + χ * mollify H (1 - Real.exp w.re) (w.im + t) :=
      funext fun t => by simp [ψ, extensionAngle, χ]
    have h1 : HasDerivAt (fun t : ℝ => w.im + t) 1 0 := (hasDerivAt_id 0).const_add _
    have h2 : HasDerivAt (fun t : ℝ => ψ (w + t * I)) ((1 - χ) + χ * D) 0 := by
      rw [e]
      exact ((h1.const_mul (1 - χ)).add ((HasDerivAt.comp (h₂ :=
        mollify H (1 - Real.exp w.re)) 0 (by simpa using hd) h1).const_mul χ)).congr_deriv
          (by ring)
    exact (HasFDerivAt.comp_hasDerivAt (l := ψ) 0 (by simpa using hψ.hasFDerivAt) hline).unique h2
  refine ⟨Complex.ofRealCLM.comp Complex.reCLM + φ.smulRight I,
    (Complex.ofRealCLM.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt).add ?_, ?_⟩
  · simpa [Complex.real_smul] using hψ.hasFDerivAt.smul_const (I : ℂ)
  suffices h : (Complex.ofRealCLM.comp Complex.reCLM + φ.smulRight I).det = φ I by
    rw [h, hφI]
    have := Real.smoothTransition.le_one (3 * Real.exp w.re - 1)
    rcases (Real.smoothTransition.nonneg (3 * Real.exp w.re - 1)).eq_or_lt with h0 | h0 <;>
      rw [← hχ] at this h0
    · rw [← h0]; norm_num
    · nlinarith [mul_pos h0 hD]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **The extension.**  An increasing lift `H` of a homeomorphism of the circle is the boundary
value of an injective map of the plane that keeps norms and is regular with positive Jacobian in
the open disc. -/
theorem exists_circleExtension (hH : Continuous H) (hm : StrictMono H)
    (hp : ∀ (t : ℝ) (k : ℤ), H (t + k * (2 * π)) = H t + k * (2 * π)) :
    ∃ E : ℂ → ℂ, Continuous E ∧ Injective E ∧ Surjective E ∧ (∀ z, ‖E z‖ = ‖z‖) ∧
      (∀ t : ℝ, E (exp (t * I)) = exp (H t * I)) ∧
      ∀ z, ‖z‖ < 1 → ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt E L z ∧ 0 < L.det := by
  classical
  let Φ := logExtension H
  let E : ℂ → ℂ := fun z => if z = 0 then 0 else exp (Φ (log z))
  have hexp : ∀ w, E (exp w) = exp (Φ w) := fun w => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
    simp only [E, exp_ne_zero, if_false]
    simp only [Φ, hk, logExtension_add_period hH hp, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hre : ∀ w, (Φ w).re = w.re := fun w => by simp [Φ, logExtension]
  have hnorm : ∀ z, ‖E z‖ = ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [E]
    · rw [← exp_log hz, hexp, norm_exp, norm_exp, hre]
  -- near a point other than the centre the extension is read in a branch of the logarithm
  have hbranch : ∀ z₀ : ℂ, z₀ ≠ 0 → ∃ L : ℂ → ℂ, L z₀ = log z₀ ∧
      HasDerivAt L z₀⁻¹ z₀ ∧ E =ᶠ[𝓝 z₀] exp ∘ Φ ∘ L := fun z₀ h0 => by
    refine ⟨fun z => log (z / z₀) + log z₀, by simp [div_self h0], ?_, ?_⟩
    · have := ((hasDerivAt_id z₀).div_const z₀).clog (by simp [div_self h0])
      simpa [div_self h0] using this.add_const (log z₀)
    · filter_upwards [isOpen_ne.mem_nhds h0] with z hz
      have : exp (log (z / z₀) + log z₀) = z := by
        rw [exp_add, exp_log (div_ne_zero hz h0), exp_log h0, div_mul_cancel₀ _ h0]
      show E z = exp (Φ (log (z / z₀) + log z₀))
      rw [← hexp, this]
  have hid : ∀ z, ‖z‖ < 1 / 3 → E z = z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · simp [E]
    · have hρ : Real.exp (log z).re = ‖z‖ := by rw [log_re, Real.exp_log (norm_pos_iff.2 h0)]
      have : Φ (log z) = log z := by
        simp only [Φ, logExtension, extensionAngle, hρ,
          Real.smoothTransition.zero_of_nonpos (by linarith : 3 * ‖z‖ - 1 ≤ 0)]
        simp
      simp only [E, h0, if_false, this, exp_log h0]
  refine ⟨E, continuous_iff_continuousAt.2 fun z₀ => ?_, fun z z' h => ?_, fun u => ?_, hnorm,
    fun t => ?_, fun z₀ hz₀ => ?_⟩
  · rcases eq_or_ne z₀ 0 with rfl | h0
    · rw [ContinuousAt, show E 0 = 0 from if_pos rfl]
      refine squeeze_zero_norm (fun z => (hnorm z).le) ?_
      simpa using continuous_norm.tendsto (0 : ℂ)
    · obtain ⟨L, -, hL, he⟩ := hbranch z₀ h0
      refine ContinuousAt.congr ?_ he.symm
      exact continuous_exp.continuousAt.comp
        ((continuous_logExtension hH).continuousAt.comp hL.continuousAt)
  · have hn : ‖z‖ = ‖z'‖ := by rw [← hnorm, h, hnorm]
    rcases eq_or_ne z 0 with rfl | h0
    · exact (norm_eq_zero.1 (hn ▸ norm_zero)).symm
    have h0' : z' ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 h0)
    simp only [E, h0, h0', if_false] at h
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
    rw [← logExtension_add_period hH hp] at hk
    have hkre : (log z).re = (log z' + k * (2 * π * I)).re := by
      have := congrArg Complex.re hk
      rwa [hre, hre] at this
    have hkim : (log z).im = (log z' + k * (2 * π * I)).im := by
      have him := congrArg Complex.im hk
      simp only [Φ, logExtension, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
        mul_zero, add_zero, zero_add] at him
      rw [← hkre] at him
      exact (strictMono_extensionAngle hH hm _).injective (by simpa using him)
    rw [← exp_log h0, Complex.ext hkre hkim, exp_add, exp_int_mul_two_pi_mul_I, mul_one,
      exp_log h0']
  · rcases eq_or_ne u 0 with rfl | h0
    · exact ⟨0, if_pos rfl⟩
    have hper : ∀ (t : ℝ) (k : ℤ), extensionAngle H ‖u‖ (t + k * (2 * π)) =
        extensionAngle H ‖u‖ t + k * (2 * π) := extensionAngle_add_period hH hp _
    have hc : Continuous fun t : ℝ => extensionAngle H ‖u‖ t := by
      have := continuous_mollify hH
      simp only [uncurry_def] at this
      have hg : Continuous fun t : ℝ => mollify H (1 - ‖u‖) t :=
        this.comp (f := fun t : ℝ => (1 - ‖u‖, t)) (by fun_prop)
      unfold extensionAngle
      fun_prop
    obtain ⟨t, ht⟩ := Circle.surjective_of_add_int_mul_two_pi hc hper u.arg
    refine ⟨exp (Real.log ‖u‖ + t * I), ?_⟩
    rw [hexp]
    have : Φ (Real.log ‖u‖ + t * I) = Real.log ‖u‖ + u.arg * I := by
      simp [Φ, logExtension, Real.exp_log (norm_pos_iff.2 h0), ht]
    rw [this, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 h0), norm_mul_exp_arg_mul_I]
  · rw [hexp]
    simp [Φ, logExtension, extensionAngle, mollify_zero,
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3 - 1)]
  · rcases lt_or_ge ‖z₀‖ (1 / 3) with hs | hs
    · refine ⟨ContinuousLinearMap.id ℝ ℂ, (hasFDerivAt_id z₀).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hs] with z hz
        exact hid z hz
      · simp [ContinuousLinearMap.det]
    · have h0 : z₀ ≠ 0 := norm_pos_iff.1 (by linarith)
      obtain ⟨L, hL₀, hL, he⟩ := hbranch z₀ h0
      have hw : (log z₀).re < 0 := by
        rw [log_re]; exact Real.log_neg (norm_pos_iff.2 h0) hz₀
      obtain ⟨A, hA, hdet⟩ := exists_hasFDerivAt_logExtension hH hm hw
      have h1 := hL.hasFDerivAt.restrictScalars ℝ
      have h2 : HasFDerivAt Φ A (L z₀) := hL₀ ▸ hA
      have h3 := (hasDerivAt_exp (Φ (L z₀))).hasFDerivAt.restrictScalars ℝ
      refine ⟨_, (h3.comp z₀ (f := Φ ∘ L) (h2.comp z₀ h1)).congr_of_eventuallyEq he, ?_⟩
      have hmul : ∀ (c : ℂ), c ≠ 0 →
          0 < (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det) := fun c hc => by
        suffices h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = normSq c
          from h ▸ normSq_pos.2 hc
        rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
          Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, normSq_apply]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hmul _ (exp_ne_zero _)) (mul_pos hdet (hmul _ (inv_ne_zero h0)))

end TuraevViro.Surfaces
