/-
Tests for Faddeev's quantum dilogarithm as a function on the line.
-/
import Canon.StateIntegral.UnitaryLine
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.Kernel
import Canon.Lemmas.StateIntegral.PhiFunctionalEquation
import Canon.Lemmas.StateIntegral.PhiMeromorphic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for `Φ_b` on the line

* for `b > 0` its values are those of `Φ_b`, of modulus one;
* it satisfies the inversion formula, and it is not constant;
* it is even in `b`, and for `b = 0` it is the constant `1`;
* it tends to `1` at `-∞` and to a constant times `exp (π i x²)` at `+∞`;
* it is the same for `b` and `1/b`;
* an analytic function on the strip with these values on the line is `Φ_b` there; it satisfies
  the shift equation, and for `b = 1` it cannot be extended across the pole at `i`.
-/

noncomputable section

open Complex
open scoped Real

namespace Complex.FaddeevPhiLineSanity

/-- For `b > 0` the values are those of `Φ_b` at real arguments. -/
theorem faddeevPhiLine_apply {b : ℝ} (hb : 0 < b) (x : ℝ) :
    faddeevPhiLine b x = faddeevPhi b x := by
  rw [faddeevPhiLine, dif_pos hb.ne']
  rfl

/-- As `Φ_{-b} = Φ_b`, it is even in `b`. -/
theorem faddeevPhiLine_neg (b : ℝ) : faddeevPhiLine (-b) = faddeevPhiLine b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [neg_zero]
  · ext x
    rw [faddeevPhiLine, faddeevPhiLine, dif_pos hb, dif_pos (neg_ne_zero.2 hb)]
    simp [faddeevPhi, abs_neg]

/-- The values have modulus one. -/
theorem norm_faddeevPhiLine (b x : ℝ) : ‖faddeevPhiLine b x‖ = 1 := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [← faddeevPhiLine_neg, faddeevPhiLine_apply (neg_pos.2 hb),
      StateIntegral.norm_faddeevPhi_real (neg_pos.2 hb)]
  · simp [faddeevPhiLine]
  · rw [faddeevPhiLine_apply hb, StateIntegral.norm_faddeevPhi_real hb]

/-- Outside the domain it is the constant `1`. -/
theorem faddeevPhiLine_zero : faddeevPhiLine 0 = 1 := by
  simp [faddeevPhiLine]

/-- At negative `b`, inside the domain, it is not the constant `1`. -/
theorem faddeevPhiLine_neg_one : faddeevPhiLine (-1) 0 = exp (π * I / 12) := by
  rw [faddeevPhiLine_neg, faddeevPhiLine_apply one_pos, ofReal_zero,
    StateIntegral.faddeevPhi_zero one_pos]
  push_cast
  ring_nf

/-- The inversion formula on the line. -/
theorem faddeevPhiLine_mul_neg {b : ℝ} (hb : 0 < b) (x : ℝ) :
    faddeevPhiLine b x * faddeevPhiLine b (-x) =
      exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) * exp (π * I * (x : ℂ) ^ 2) := by
  rw [faddeevPhiLine_apply hb, faddeevPhiLine_apply hb, ofReal_neg,
    StateIntegral.faddeevPhi_mul_neg hb (by simp only [ofReal_im, abs_zero]; positivity)]

/-- At the origin of `b = 1` the value is `exp (π i / 12)`, so the function is not constant `1`. -/
theorem faddeevPhiLine_one_zero :
    faddeevPhiLine 1 0 = exp (π * I / 12) ∧ faddeevPhiLine 1 0 ≠ 1 := by
  have h : faddeevPhiLine 1 0 = exp (π * I / 12) := by
    rw [faddeevPhiLine_apply one_pos, ofReal_zero, StateIntegral.faddeevPhi_zero one_pos]
    push_cast
    ring_nf
  refine ⟨h, fun h1 => ?_⟩
  have := congrArg Complex.im (h.symm.trans h1)
  rw [show (π : ℂ) * I / 12 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
    one_im] at this
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' this

/-- It tends to `1` at `-∞`, which separates it from its reflection `x ↦ Φ_b (-x)`. -/
theorem tendsto_faddeevPhiLine_atBot {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun x : ℝ => faddeevPhiLine b x) Filter.atBot (nhds 1) := by
  have hs : ∀ x : ℝ, |(x : ℂ).im| < (b + b⁻¹) / 2 := fun x => by
    rw [ofReal_im, abs_zero]; positivity
  have h := ((continuous_exp.tendsto _).comp
    (StateIntegral.tendsto_phiLog hb (d := 0) (by simpa using hs 0))).comp
    Filter.tendsto_neg_atBot_atTop
  rw [exp_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, ofReal_neg, neg_neg, add_zero]
  rw [faddeevPhiLine_apply hb]
  exact (StateIntegral.faddeevPhi_eq hb (hs x)).symm

/-- At `+∞` it is `exp (π i (b² + b⁻²) / 12) exp (π i x²)` up to a term that tends to zero. -/
theorem tendsto_faddeevPhiLine_atTop {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun x : ℝ => faddeevPhiLine b x * exp (-(π * I * (x : ℂ) ^ 2))) Filter.atTop
      (nhds (exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))) := by
  have h := ((tendsto_faddeevPhiLine_atBot hb).comp Filter.tendsto_neg_atTop_atBot).inv₀
    (one_ne_zero (α := ℂ))
  rw [inv_one] at h
  have h' := h.const_mul (exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))
  rw [mul_one] at h'
  refine h'.congr fun x => ?_
  have hne : faddeevPhiLine b (-x) ≠ 0 := fun e => by
    simpa [e] using norm_faddeevPhiLine b (-x)
  simp only [Function.comp_apply]
  rw [eq_comm, exp_neg, eq_mul_inv_iff_mul_eq₀ hne, mul_right_comm,
    faddeevPhiLine_mul_neg hb x, mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), mul_one]

/-- An analytic function on the strip which has these values on the line is `Φ_b` there. -/
theorem eqOn_faddeevPhi_of_line {b : ℝ} (hb : 0 < b) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z | |z.im| < (b + b⁻¹) / 2})
    (h : ∀ x : ℝ, g x = faddeevPhiLine b x) :
    Set.EqOn g (faddeevPhi b) {z | |z.im| < (b + b⁻¹) / 2} := by
  have hU : IsOpen {z : ℂ | |z.im| < (b + b⁻¹) / 2} := isOpen_lt (by fun_prop) continuous_const
  have hc : IsPreconnected {z : ℂ | |z.im| < (b + b⁻¹) / 2} := by
    rw [show {z : ℂ | |z.im| < (b + b⁻¹) / 2} =
      imLm ⁻¹' Set.Ioo (-((b + b⁻¹) / 2)) ((b + b⁻¹) / 2) from Set.ext fun z => by simp [abs_lt]]
    exact ((convex_Ioo _ _).linear_preimage imLm).isPreconnected
  have hΦ : DifferentiableOn ℂ (faddeevPhi b) {z | |z.im| < (b + b⁻¹) / 2} := fun z hz =>
    (StateIntegral.differentiableAt_faddeevPhi hb hz).differentiableWithinAt
  refine (hg.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hΦ.analyticOnNhd hU) hc
    (z₀ := 0) (by simp only [Set.mem_ofPred_eq, zero_im, abs_zero]; positivity) ?_
  have ht : Filter.Tendsto ((↑) : ℝ → ℂ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    have := continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (x := (0 : ℝ)) (s := {0}ᶜ) (t := {(0 : ℂ)}ᶜ) fun x hx => by simpa using hx
    simpa using this
  exact ht.frequently (Filter.Eventually.frequently
    (Filter.Eventually.of_forall fun x => (h x).trans (faddeevPhiLine_apply hb x)))

/-- It is the same for `b` and `1/b`. -/
theorem faddeevPhiLine_inv {b : ℝ} (hb : 0 < b) :
    faddeevPhiLine b⁻¹ = faddeevPhiLine b := by
  ext x
  rw [faddeevPhiLine_apply hb, faddeevPhiLine_apply (inv_pos.2 hb)]
  simp only [StateIntegral.faddeevPhi_cases hb, StateIntegral.faddeevPhi_cases (inv_pos.2 hb),
    StateIntegral.phiUpper, StateIntegral.phiLower, StateIntegral.phiStep,
    StateIntegral.phiLog_inv, inv_inv, min_comm b⁻¹ b, add_comm b⁻¹ b]

/-- The continuation of the values on the line changes by the factor `1 + exp (2πβx)` between
`x + iβ/2` and `x - iβ/2`, for `β = min b b⁻¹`. -/
theorem continuation_sub_half {b : ℝ} (hb : 0 < b) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z | |z.im| < (b + b⁻¹) / 2})
    (h : ∀ x : ℝ, g x = faddeevPhiLine b x) (x : ℝ) :
    g (x - (min b b⁻¹ : ℝ) / 2 * I) =
      (1 + exp (2 * π * (min b b⁻¹ : ℝ) * x)) * g (x + (min b b⁻¹ : ℝ) / 2 * I) := by
  have hm : |(min b b⁻¹ : ℝ) / 2| < (b + b⁻¹) / 2 := by
    have := inv_pos.2 hb
    rw [abs_of_pos (by positivity)]
    linarith [min_le_left b b⁻¹]
  have e := eqOn_faddeevPhi_of_line hb hg h
  have h1 : ((x : ℂ) - (min b b⁻¹ : ℝ) / 2 * I) ∈ {z : ℂ | |z.im| < (b + b⁻¹) / 2} := by
    simpa [abs_neg] using hm
  have h2 : ((x : ℂ) + (min b b⁻¹ : ℝ) / 2 * I) ∈ {z : ℂ | |z.im| < (b + b⁻¹) / 2} := by
    simpa using hm
  rw [e h1, e h2]
  refine StateIntegral.faddeevPhi_sub_half hb fun h0 => ?_
  rw [StateIntegral.phiStep] at h0
  have := congrArg Complex.re h0
  rw [show 2 * (π : ℂ) * (min b b⁻¹ : ℝ) * x = ((2 * π * min b b⁻¹ * x : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp, add_re, one_re, ofReal_re, zero_re] at this
  linarith [Real.exp_pos (2 * π * min b b⁻¹ * x)]

/-- For `b = 1` the values on the line do not continue holomorphically beyond `|Im z| < 1`: the
continuation has a pole at `i`. -/
theorem not_exists_continuation_across_pole {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z | |z.im| < 1 + δ} ∧
      ∀ x : ℝ, g x = faddeevPhiLine 1 x := by
  rintro ⟨g, hg, h⟩
  have hV : IsOpen {z : ℂ | |z.im| < 1 / 2 + δ} := isOpen_lt (by fun_prop) continuous_const
  have hc : IsPreconnected {z : ℂ | |z.im| < 1 / 2 + δ} := by
    rw [show {z : ℂ | |z.im| < 1 / 2 + δ} =
      imLm ⁻¹' Set.Ioo (-(1 / 2 + δ)) (1 / 2 + δ) from Set.ext fun z => by simp [abs_lt]]
    exact ((convex_Ioo _ _).linear_preimage imLm).isPreconnected
  have hl : DifferentiableOn ℂ (fun z => g (z - 1 / 2 * I)) {z | |z.im| < 1 / 2 + δ} :=
    hg.comp (by fun_prop) fun z hz => by
      simp only [Set.mem_ofPred_eq, abs_lt] at hz ⊢
      norm_num
      constructor <;> linarith [hz.1, hz.2]
  have hr : DifferentiableOn ℂ (fun z => (1 + exp (2 * π * z)) * g (z + 1 / 2 * I))
      {z | |z.im| < 1 / 2 + δ} :=
    DifferentiableOn.mul (by fun_prop) (hg.comp (by fun_prop) fun z hz => by
      simp only [Set.mem_ofPred_eq, abs_lt] at hz ⊢
      norm_num
      constructor <;> linarith [hz.1, hz.2])
  have hs : {z : ℂ | |z.im| < ((1 : ℝ) + 1⁻¹) / 2} ⊆ {z | |z.im| < 1 + δ} := fun z hz => by
    simp only [Set.mem_ofPred_eq, inv_one] at hz ⊢
    linarith
  have hline : ∀ x : ℝ, g ((x : ℂ) - 1 / 2 * I) =
      (1 + exp (2 * π * (x : ℂ))) * g ((x : ℂ) + 1 / 2 * I) := fun x => by
    simpa using continuation_sub_half one_pos (hg.mono hs) h x
  have ht : Filter.Tendsto ((↑) : ℝ → ℂ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    have := continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (x := (0 : ℝ)) (s := {0}ᶜ) (t := {(0 : ℂ)}ᶜ) fun x hx => by simpa using hx
    simpa using this
  have he := (hl.analyticOnNhd hV).eqOn_of_preconnected_of_frequently_eq (hr.analyticOnNhd hV) hc
    (z₀ := 0) (by simp; positivity)
    (ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall hline)))
    (x := 1 / 2 * I) (by simp [abs_lt]; constructor <;> linarith)
  simp only [sub_self] at he
  rw [show 2 * (π : ℂ) * (1 / 2 * I) = π * I by ring, exp_pi_mul_I, add_neg_cancel, zero_mul] at he
  have hn := norm_faddeevPhiLine 1 0
  rw [← h 0, ofReal_zero, he, norm_zero] at hn
  exact zero_ne_one hn

end Complex.FaddeevPhiLineSanity

end
