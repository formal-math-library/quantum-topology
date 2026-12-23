import Canon.Skein.Cluster.QuantumDilogarithm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open MeasureTheory TensorProduct ComplexConjugate

namespace Complex

open Real in
/-- Modular duality `φ^ħ(z) = ħ φ^{1/ħ}(z/ħ)` for `ħ > 0` (substitute `p = p'/ħ`).
Catalogue: qt-def-faddeev-s-quantum-dilogarithm. -/
theorem quantumLog_modular {ħ : ℝ} (hħ : 0 < ħ) (z : ℂ) :
    quantumLog ħ z = ħ * quantumLog ħ⁻¹ (z / ħ) := by
  have hħ0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have hc : (ħ : ℂ) * ((min 1 ħ⁻¹ / 2 : ℝ) : ℂ) = ((min 1 ħ / 2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← mul_div_assoc, mul_min_of_nonneg _ _ hħ.le, mul_one,
      mul_inv_cancel₀ hħ.ne', min_comm]
  have key : ∀ G H : ℝ → ℂ, (∀ t, G t = H (ħ * t)) →
      -((π : ℂ) * ħ / 2) * ∫ t, G t = ħ * (-((π : ℂ) * ((ħ⁻¹ : ℝ) : ℂ) / 2) * ∫ t, H t) := by
    intro G H hGH
    simp_rw [hGH]
    rw [Measure.integral_comp_mul_left H ħ, abs_of_pos (inv_pos.2 hħ), real_smul]
    push_cast
    field_simp
  simp only [quantumLog, inv_inv]
  rw [← hc]
  generalize ((min 1 ħ⁻¹ / 2 : ℝ) : ℂ) = c
  refine key _ _ fun t => ?_
  push_cast
  rw [show -I * (↑ħ * ↑t + ↑ħ * c * I) * (z / ↑ħ) = -I * (↑t + c * I) * z by
      field_simp,
    show (↑π : ℂ) * (↑ħ * ↑t + ↑ħ * c * I) = ↑π * ↑ħ * (↑t + c * I) by ring,
    show (↑π : ℂ) * (↑ħ)⁻¹ * (↑ħ * ↑t + ↑ħ * c * I) = ↑π * (↑t + c * I) by
      field_simp,
    mul_comm (sinh (↑π * ↑ħ * (↑t + c * I)))]

open Real in
/-- `φ^ħ` is real on the real axis: `conj φ^ħ(x) = φ^ħ(x)` (the contour is symmetric under
`p ↦ -p̄`).
Catalogue: qt-def-faddeev-s-quantum-dilogarithm. -/
theorem conj_quantumLog (ħ x : ℝ) : conj (quantumLog ħ x) = quantumLog ħ x := by
  have key : ∀ (a : ℂ) (G : ℝ → ℂ), conj a = a → (∀ t, conj (G t) = G (-t)) →
      conj (a * ∫ t, G t) = a * ∫ t, G t := by
    intro a G ha hG
    rw [map_mul, ha, ← integral_conj]
    simp_rw [hG]
    congr 1
    simpa using Measure.integral_comp_mul_left G (-1)
  simp only [quantumLog]
  generalize min 1 ħ⁻¹ / 2 = c
  refine key _ _ ?_ fun t => ?_
  · simp [map_div₀, conj_ofReal, map_ofNat (starRingEnd ℂ) 2]
  · have hw : conj ((t : ℂ) + c * I) = -(((-t : ℝ) : ℂ) + c * I) := by
      rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; push_cast; ring
    simp only [map_div₀, map_mul, ← exp_conj, ← sinh_conj, map_neg, conj_I, conj_ofReal, hw,
      mul_neg, neg_mul, neg_neg, sinh_neg]

section Antisymmetry

open Filter Topology Set

/-- `‖sinh (a + b i)‖² = sinh² a + sin² b`. -/
theorem normSq_sinh_add_mul_I (a b : ℝ) :
    normSq (sinh (a + b * I)) = Real.sinh a ^ 2 + Real.sin b ^ 2 := by
  rw [sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin,
    ← ofReal_cos, normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  linear_combination (Real.sinh a ^ 2) * Real.sin_sq_add_cos_sq b +
    (Real.sin b ^ 2) * Real.cosh_sq a

/-- Lower bounds for `‖sinh (k (r + s i))‖`. -/
theorem norm_sinh_ge (k r s : ℝ) :
    |Real.sin (k * s)| * Real.cosh (k * r) ≤ ‖sinh (k * (r + s * I))‖ ∧
      |Real.sinh (k * r)| ≤ ‖sinh (k * (r + s * I))‖ := by
  have h := normSq_sinh_add_mul_I (k * r) (k * s)
  rw [show (k : ℂ) * (r + s * I) = ((k * r : ℝ) : ℂ) + ((k * s : ℝ) : ℂ) * I by push_cast; ring]
  rw [normSq_eq_norm_sq] at h
  have hn := norm_nonneg (sinh (((k * r : ℝ) : ℂ) + ((k * s : ℝ) : ℂ) * I))
  have hs1 : Real.sin (k * s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hc := Real.cosh_sq (k * r)
  constructor
  · refine (pow_le_pow_iff_left₀ (by positivity) hn two_ne_zero).1 ?_
    rw [mul_pow, sq_abs, hc, h]
    nlinarith [mul_le_mul_of_nonneg_right hs1 (sq_nonneg (Real.sinh (k * r)))]
  · refine (pow_le_pow_iff_left₀ (abs_nonneg _) hn two_ne_zero).1 ?_
    rw [sq_abs, h]; nlinarith [sq_nonneg (Real.sin (k * s))]

/-- `|v| ≤ |sinh v|`. -/
theorem abs_le_abs_sinh (v : ℝ) : |v| ≤ |Real.sinh v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]
    exact Real.self_le_sinh_iff.2 h
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.sinh_neg]
    exact Real.self_le_sinh_iff.2 (by linarith)

/-- `1 + t² ≤ cosh (π t)`. -/
theorem one_add_sq_le_cosh_pi_mul (t : ℝ) : 1 + t ^ 2 ≤ Real.cosh (Real.pi * t) := by
  have h2 := Real.cosh_two_mul (Real.pi * t / 2)
  rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring, Real.cosh_sq] at h2
  have h := abs_le_abs_sinh (Real.pi * t / 2)
  have h' : (Real.pi * t / 2) ^ 2 ≤ Real.sinh (Real.pi * t / 2) ^ 2 := sq_le_sq.2 h
  have hp : 2 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg t]

/-- A continuous function bounded by `K / cosh (π t)` is integrable. -/
theorem integrable_of_le_sech {g : ℝ → ℂ} (hg : Continuous g) (K : ℝ)
    (hK : ∀ t, ‖g t‖ ≤ K / Real.cosh (Real.pi * t)) : Integrable g := by
  refine (integrable_inv_one_add_sq.const_mul |K|).mono' hg.aestronglyMeasurable
    (.of_forall fun t => (hK t).trans ?_)
  have hc := Real.cosh_pos (Real.pi * t)
  have h1 := one_add_sq_le_cosh_pi_mul t
  rw [div_le_iff₀ hc]
  calc K ≤ |K| := le_abs_self K
    _ = |K| * (1 + t ^ 2)⁻¹ * (1 + t ^ 2) := by field_simp
    _ ≤ |K| * (1 + t ^ 2)⁻¹ * Real.cosh (Real.pi * t) := by gcongr
  
/-- `∫ dt / cosh (π t) = 1`. -/
theorem integral_sech : ∫ t : ℝ, 1 / Real.cosh (Real.pi * t) = 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 2 / Real.pi * Real.arctan (Real.exp (Real.pi * t)))
      (1 / Real.cosh (Real.pi * t)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul Real.pi).exp.arctan).const_mul (2 / Real.pi)
    refine this.congr_deriv ?_
    simp only [id]
    have he := Real.exp_pos (Real.pi * t)
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have hi : Integrable fun t : ℝ => 1 / Real.cosh (Real.pi * t) := by
    have : Integrable fun t : ℝ => ((1 / Real.cosh (Real.pi * t) : ℝ) : ℂ) :=
      integrable_of_le_sech (continuous_ofReal.comp (continuous_const.div (by fun_prop)
        fun t => (Real.cosh_pos _).ne')) 1 fun t => by
        rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact this.re
  rw [integral_of_hasDerivAt_of_tendsto hd hi (m := 0) (n := 1)]
  · ring
  · have := (Real.continuous_arctan.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos))
    simpa using this.const_mul (2 / Real.pi)
  · have := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos))
    have := this.const_mul (2 / Real.pi)
    rwa [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp] at this

/-- Cauchy's theorem on a horizontal strip `a ≤ Im p ≤ b` with decay on vertical sides. -/
theorem integral_line_eq_of_strip {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ z : ℂ, z.im ∈ Icc a b → DifferentiableAt ℂ F z)
    (ha : Integrable fun t : ℝ => F (t + a * I)) (hb : Integrable fun t : ℝ => F (t + b * I))
    (B : ℝ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hbd : ∀ R : ℝ, 1 ≤ R → ∀ y ∈ Icc a b, ‖F (R + y * I)‖ ≤ B R ∧ ‖F (-R + y * I)‖ ≤ B R) :
    ∫ t : ℝ, F (t + a * I) = ∫ t : ℝ, F (t + b * I) := by
  have hrect : ∀ R : ℝ, (∫ x in -R..R, F (x + a * I)) - (∫ x in -R..R, F (x + b * I)) =
      -(I • (∫ y in a..b, F (R + y * I)) - I • (∫ y in a..b, F (-R + y * I))) := by
    intro R
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F (-R + a * I) (R + b * I)
      (fun z hz => (hF z (by
        have := hz.2
        simp only [add_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero,
          mul_one, add_zero, neg_zero, zero_add, Set.mem_preimage] at this
        rwa [uIcc_of_le hab] at this)).differentiableWithinAt)
    simp only [add_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero,
      mul_one, add_zero, neg_zero, zero_add, add_re, neg_re, mul_re, sub_zero,
      ofReal_neg] at h
    linear_combination h
  have hlim := ((intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id))
  have hV : Tendsto (fun R : ℝ => -(I • (∫ y in a..b, F (R + y * I)) -
      I • (∫ y in a..b, F (-R + y * I)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R => 2 * ((b - a) * B R)) atTop (𝓝 0) := by
      simpa using (hB.const_mul (b - a)).const_mul 2
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 1] with R hR
    have h1 : ∀ s : ℝ, (s = R ∨ s = -R) →
        ‖∫ y in a..b, F (s + y * I)‖ ≤ (b - a) * B R := fun s hs => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun y : ℝ => F (s + y * I)) (C := B R) fun y hy => by
          rw [uIoc_of_le hab] at hy
          rcases hs with h | h
          · rw [h]; exact (hbd R hR y (Ioc_subset_Icc_self hy)).1
          · rw [h, ofReal_neg]; exact (hbd R hR y (Ioc_subset_Icc_self hy)).2
      rwa [abs_of_nonneg (sub_nonneg.2 hab), mul_comm] at this
    rw [norm_neg]
    calc ‖I • (∫ y in a..b, F (R + y * I)) - I • ∫ y in a..b, F (-R + y * I)‖
        ≤ ‖I • (∫ y in a..b, F (R + y * I))‖ + ‖I • ∫ y in a..b, F (-R + y * I)‖ :=
          norm_sub_le _ _
      _ ≤ (b - a) * B R + (b - a) * B R := by
          rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
          exact add_le_add (h1 R (.inl rfl)) (by simpa using h1 (-R) (.inr rfl))
      _ = 2 * ((b - a) * B R) := by ring
  have := tendsto_nhds_unique hlim (hV.congr fun R => (hrect R).symm)
  exact sub_eq_zero.1 this

/-- The `dslope` at `0` of an odd function is even. -/
theorem dslope_zero_neg {f : ℂ → ℂ} (hodd : ∀ p, f (-p) = -f p) (p : ℂ) :
    dslope f 0 (-p) = dslope f 0 p := by
  by_cases hp : p = 0
  · rw [hp, neg_zero]
  · rw [dslope_of_ne _ (neg_ne_zero.2 hp), dslope_of_ne _ hp, slope_def_field,
      slope_def_field, hodd]
    have h0 : f 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linear_combination this / 2
    rw [h0]; simp only [sub_zero, neg_div_neg_eq]

/-- An even function has derivative `0` at `0`. -/
theorem deriv_zero_of_even {g : ℂ → ℂ} (h : ∀ p, g (-p) = g p) : deriv g 0 = 0 := by
  have := deriv_comp_neg (f := g) (x := (0 : ℂ))
  rw [show (fun x => g (-x)) = g from funext h, neg_zero] at this
  linear_combination this / 2

/-- `dslope f 0 p = f p / p` for `f 0 = 0`, `p ≠ 0`. -/
theorem dslope_zero_eq {f : ℂ → ℂ} (h0 : f 0 = 0) {p : ℂ} (hp : p ≠ 0) :
    dslope f 0 p = f p / p := by
  rw [dslope_of_ne _ hp, slope_def_field, h0, sub_zero, sub_zero]

/-- The `dslope` of an entire function is entire. -/
theorem differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) := by
  rw [← differentiableOn_univ] at hf ⊢
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hf

/-- `sinh (k z) ≠ 0` for `z ≠ 0` in the strip `k |Im z| < π`. -/
theorem sinh_mul_ne_zero {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ≠ 0)
    (him : k * |z.im| < Real.pi) : sinh (k * z) ≠ 0 := by
  have e : (k : ℂ) * z = k * (z.re + z.im * I) := by rw [re_add_im]
  rw [e, ← norm_pos_iff]
  have hb := norm_sinh_ge k z.re z.im
  by_cases hi : z.im = 0
  · have hr : z.re ≠ 0 := fun hr => hz (Complex.ext hr hi)
    refine lt_of_lt_of_le ?_ hb.2
    exact lt_of_lt_of_le (by positivity) (abs_le_abs_sinh (k * z.re))
  · have hs : Real.sin (k * z.im) ≠ 0 := by
      rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [neg_abs_le z.im])
        (by nlinarith [le_abs_self z.im])]
      exact mul_ne_zero hk.ne' hi
    exact lt_of_lt_of_le (by have := Real.cosh_pos (k * z.re); positivity) hb.1

/-- `‖w⁻¹‖ ≤ m⁻¹` when `0 < m ≤ ‖w‖`. -/
theorem norm_inv_le_of_le {w : ℂ} {m : ℝ} (hm : 0 < m) (h : m ≤ ‖w‖) : ‖w⁻¹‖ ≤ m⁻¹ := by
  rw [norm_inv]; exact inv_anti₀ hm h

open Real in
/-- The quantum-logarithm integrand. -/
def qlIntegrand (ħ : ℝ) (z p : ℂ) : ℂ :=
  exp (-I * p * z) / (sinh (π * p) * sinh (π * ħ * p))

open Real in
/-- `quantumLog` through `qlIntegrand`. -/
theorem quantumLog_eq_integral (ħ : ℝ) (z : ℂ) : quantumLog ħ z =
    -((π : ℂ) * ħ / 2) * ∫ t : ℝ, qlIntegrand ħ z (t + ((min 1 ħ⁻¹ / 2 : ℝ) : ℂ) * I) := rfl

open Real in
/-- `φ^ħ(−x)` is the integral of the `x` integrand on the line `Im p = −c`. -/
theorem integral_qlIntegrand_neg (ħ c x : ℝ) :
    ∫ t : ℝ, qlIntegrand ħ (-(x : ℂ)) (t + c * I) =
      ∫ t : ℝ, qlIntegrand ħ x (t + ((-c : ℝ) : ℂ) * I) := by
  rw [← integral_neg_eq_self (fun t : ℝ => qlIntegrand ħ x (t + ((-c : ℝ) : ℂ) * I))]
  congr 1; ext t
  simp only [qlIntegrand]
  rw [show -I * ((t : ℂ) + c * I) * -(x : ℂ) = -I * (((-t : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * I) * x by
      push_cast; ring,
    show (π : ℂ) * ((t : ℂ) + c * I) = -(π * (((-t : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * I)) by
      push_cast; ring,
    show (π : ℂ) * ħ * ((t : ℂ) + c * I) = -(π * ħ * (((-t : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * I)) by
      push_cast; ring, sinh_neg, sinh_neg, neg_mul_neg]

open Real in
/-- `∫ 1 / sinh (π (t + c i)) dt = -i` for `0 < c ≤ 1/2`. -/
theorem integral_inv_sinh_line {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2) :
    ∫ t : ℝ, (sinh (π * ((t : ℂ) + c * I)))⁻¹ = -I := by
  have hline : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 →
      Integrable fun t : ℝ => (sinh (π * ((t : ℂ) + y * I)))⁻¹ := by
    intro y hy hy1
    have hs : 0 < |Real.sin (π * y)| := abs_pos.2 (Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hne : ∀ t : ℝ, sinh (π * ((t : ℂ) + y * I)) ≠ 0 := fun t =>
      sinh_mul_ne_zero Real.pi_pos (fun h => by simpa [hy.ne'] using congrArg im h)
        (by simp [abs_of_pos hy]; nlinarith [Real.pi_pos])
    refine integrable_of_le_sech ((by fun_prop : Continuous fun t : ℝ =>
      sinh (π * ((t : ℂ) + y * I))).inv₀ hne) |Real.sin (π * y)|⁻¹ fun t => ?_
    have hc := Real.cosh_pos (π * t)
    refine (norm_inv_le_of_le (by positivity) (norm_sinh_ge π t y).1).trans (le_of_eq ?_)
    rw [mul_inv, div_eq_mul_inv]
  have hstrip := integral_line_eq_of_strip (F := fun p => (sinh (π * p))⁻¹) hc1
    (fun z hz => by
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at hz; linarith [hz.1]
      have hzi : |z.im| = z.im := abs_of_pos (by linarith [hz.1])
      exact ((by fun_prop : DifferentiableAt ℂ (fun p => sinh (π * p)) z)).inv
        (sinh_mul_ne_zero Real.pi_pos hz0 (by rw [hzi]; nlinarith [hz.2, Real.pi_pos])))
    (hline c hc hc1) (hline (1 / 2) (by norm_num) le_rfl) (fun R => R⁻¹)
    tendsto_inv_atTop_zero (fun R hR y _ => by
      have h1 : ∀ r : ℝ, R ≤ |r| → ‖(sinh (π * ((r : ℂ) + y * I)))⁻¹‖ ≤ R⁻¹ := fun r hr =>
        norm_inv_le_of_le (by linarith) (by
          refine le_trans ?_ ((abs_le_abs_sinh _).trans (norm_sinh_ge π r y).2)
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.two_le_pi, abs_nonneg r])
      refine ⟨h1 R (le_abs_self R), ?_⟩
      have := h1 (-R) (by rw [abs_neg]; exact le_abs_self R)
      simpa using this)
  rw [hstrip]
  have hhalf : ∀ t : ℝ, (sinh (π * ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)))⁻¹ =
      -I * ((1 / Real.cosh (π * t) : ℝ) : ℂ) := by
    intro t
    rw [show (π : ℂ) * ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) = ((π * t : ℝ) : ℂ) + (π / 2 : ℂ) * I by
      push_cast; ring, sinh_add, sinh_mul_I, cosh_mul_I, cos_pi_div_two, sin_pi_div_two]
    push_cast [ofReal_cosh]
    rw [mul_zero, zero_add, one_mul, mul_inv, inv_I]; ring
  simp_rw [hhalf]
  rw [integral_const_mul, integral_complex_ofReal, integral_sech]; simp

open Real in
/-- The two contours differ by the residue at the double pole `p = 0`:
`∫_{Im p = c} − ∫_{Im p = −c} = −2x/(πħ)`. -/
theorem integral_qlIntegrand_sub {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (hcħ : ħ * c ≤ 1 / 2) (x : ℝ) :
    (∫ t : ℝ, qlIntegrand ħ x (t + c * I)) - (∫ t : ℝ, qlIntegrand ħ x (t + ((-c : ℝ) : ℂ) * I))
      = -2 * x / (π * ħ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hħ0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  set S : ℂ → ℂ := fun p => sinh (π * p) with hSdef
  set T : ℂ → ℂ := fun p => sinh (π * ħ * p) with hTdef
  set e : ℂ → ℂ := fun p => exp (-I * p * x) with hedef
  have hSd : Differentiable ℂ S := by fun_prop
  have hTd : Differentiable ℂ T := by fun_prop
  have hed : Differentiable ℂ e := by fun_prop
  set S₁ := dslope S 0 with hS₁def
  set T₁ := dslope T 0 with hT₁def
  set E₁ := dslope e 0 with hE₁def
  have hS₁d := differentiable_dslope hSd
  have hT₁d := differentiable_dslope hTd
  have hE₁d := differentiable_dslope hed
  have hS0 : S 0 = 0 := by simp [S]
  have hT0 : T 0 = 0 := by simp [T]
  have he0 : e 0 = 1 := by simp [e]
  have hS₁0 : S₁ 0 = π := by
    rw [hS₁def, dslope_same]
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).csinh
    simpa using this.deriv
  have hT₁0 : T₁ 0 = π * ħ := by
    rw [hT₁def, dslope_same]
    have := ((hasDerivAt_id (0 : ℂ)).const_mul ((π : ℂ) * ħ)).csinh
    simpa using this.deriv
  have hE₁0 : E₁ 0 = -I * x := by
    rw [hE₁def, dslope_same]
    have := (((hasDerivAt_id (0 : ℂ)).const_mul (-I)).mul_const (x : ℂ)).cexp
    have h : HasDerivAt e (cexp (-I * id 0 * x) * (-I * 1 * x)) 0 := this
    rw [h.deriv]; simp
  have hdS₁ : deriv S₁ 0 = 0 := deriv_zero_of_even (dslope_zero_neg fun p => by simp [S])
  have hdT₁ : deriv T₁ 0 = 0 := deriv_zero_of_even (dslope_zero_neg fun p => by simp [T])
  set W : ℂ → ℂ := fun p => ħ * E₁ p * S₁ p + I * x / π * S₁ p * T₁ p with hWdef
  set Y : ℂ → ℂ := fun p => ħ * S₁ p - T₁ p + p * W p with hYdef
  have hWd : Differentiable ℂ W := by fun_prop
  have hYd : Differentiable ℂ Y := by fun_prop
  have hW0 : W 0 = 0 := by simp only [W, hS₁0, hT₁0, hE₁0]; field_simp; ring
  have hY0 : Y 0 = 0 := by simp only [Y, hS₁0, hT₁0, hW0]; ring
  have hdY : dslope Y 0 0 = 0 := by
    rw [dslope_same]
    have := (((hS₁d 0).hasDerivAt.const_mul (ħ : ℂ)).sub (hT₁d 0).hasDerivAt).add
      ((hasDerivAt_id (0 : ℂ)).mul (hWd 0).hasDerivAt)
    have h : HasDerivAt Y (ħ * deriv S₁ 0 - deriv T₁ 0 + (1 * W 0 + (0 : ℂ) * deriv W 0)) 0 :=
      this
    rw [h.deriv, hdS₁, hdT₁, hW0]; simp
  set Z := dslope (dslope Y 0) 0 with hZdef
  have hZd : Differentiable ℂ Z := differentiable_dslope (differentiable_dslope hYd)
  set c₂ : ℂ := -I * x / (π * ħ) with hc₂def
  set G : ℂ → ℂ := fun p => Z p / (ħ * S₁ p ^ 2 * T₁ p)
  have hSne : ∀ z : ℂ, z ≠ 0 → |z.im| ≤ c → S z ≠ 0 := fun z hz hzi =>
    sinh_mul_ne_zero Real.pi_pos hz (by
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hzi Real.pi_pos.le])
  have hTne : ∀ z : ℂ, z ≠ 0 → |z.im| ≤ c → T z ≠ 0 := fun z hz hzi => by
    have := sinh_mul_ne_zero (mul_pos Real.pi_pos hħ) hz (by
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hzi (mul_pos Real.pi_pos hħ).le])
    simpa [T] using this
  have hS₁ne : ∀ z : ℂ, |z.im| ≤ c → S₁ z ≠ 0 := fun z hzi => by
    by_cases hz : z = 0
    · rw [hz, hS₁0]; exact hπ
    · rw [hS₁def, dslope_zero_eq hS0 hz]; exact div_ne_zero (hSne z hz hzi) hz
  have hT₁ne : ∀ z : ℂ, |z.im| ≤ c → T₁ z ≠ 0 := fun z hzi => by
    by_cases hz : z = 0
    · rw [hz, hT₁0]; exact mul_ne_zero hπ hħ0
    · rw [hT₁def, dslope_zero_eq hT0 hz]; exact div_ne_zero (hTne z hz hzi) hz
  have hdec : ∀ p : ℂ, p ≠ 0 → |p.im| ≤ c →
      qlIntegrand ħ x p = G p + (ħ : ℂ)⁻¹ * (S p)⁻¹ ^ 2 + c₂ * (S p)⁻¹ := by
    intro p hp hpi
    have hSp := hSne p hp hpi
    have hTp := hTne p hp hpi
    have hZ : Z p = Y p / p ^ 2 := by
      rw [hZdef, dslope_zero_eq hdY hp, dslope_zero_eq hY0 hp]; ring
    have h1 : S₁ p = S p / p := dslope_zero_eq hS0 hp
    have h2 : T₁ p = T p / p := dslope_zero_eq hT0 hp
    have h3 : E₁ p = (e p - 1) / p := by
      rw [hE₁def, dslope_of_ne _ hp, slope_def_field, he0, sub_zero]
    have hq : qlIntegrand ħ x p = e p / (S p * T p) := rfl
    simp only [G, hZ, Y, W, h1, h2, h3, hq, c₂]
    field_simp
    ring
  have hsin : ∀ k y : ℝ, 0 < k → y ≠ 0 → k * |y| ≤ π / 2 → 0 < |Real.sin (k * y)| := by
    intro k y hk hy hky
    refine abs_pos.2 fun h => ?_
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [neg_abs_le y, Real.pi_pos])
      (by nlinarith [le_abs_self y, Real.pi_pos])] at h
    exact mul_ne_zero hk.ne' hy h
  have hne0 : ∀ (t y : ℝ), y ≠ 0 → ((t : ℂ) + y * I) ≠ 0 := fun t y hy h => hy (by
    simpa using congrArg im h)
  have hnormS : ∀ t y : ℝ, |Real.sin (π * y)| * Real.cosh (π * t) ≤ ‖S (t + y * I)‖ ∧
      |Real.sinh (π * t)| ≤ ‖S (t + y * I)‖ := fun t y => norm_sinh_ge π t y
  have hnormT : ∀ t y : ℝ, |Real.sin (π * ħ * y)| * Real.cosh (π * ħ * t) ≤ ‖T (t + y * I)‖ ∧
      |Real.sinh (π * ħ * t)| ≤ ‖T (t + y * I)‖ := fun t y => by
    have := norm_sinh_ge (π * ħ) t y; push_cast at this; exact this
  have hnorme : ∀ t y : ℝ, ‖e (t + y * I)‖ = Real.exp (y * x) := fun t y => by
    simp only [e, norm_exp]; congr 1; simp
  have hqe : ∀ p, qlIntegrand ħ x p = e p * (S p)⁻¹ * (T p)⁻¹ := fun p => by
    simp only [qlIntegrand, e, S, T]; ring
  have hline : ∀ y : ℝ, y ≠ 0 → |y| ≤ c →
      Integrable (fun t : ℝ => qlIntegrand ħ x (t + y * I)) ∧
      Integrable (fun t : ℝ => (ħ : ℂ)⁻¹ * (S (t + y * I))⁻¹ ^ 2) ∧
      Integrable (fun t : ℝ => (S (t + y * I))⁻¹) := by
    intro y hy hyc
    have hσ := hsin π y Real.pi_pos hy (by nlinarith [Real.pi_pos])
    have hτ := hsin (π * ħ) y (mul_pos Real.pi_pos hħ) hy (by
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hyc (mul_pos Real.pi_pos hħ).le])
    have him : ∀ t : ℝ, |((t : ℂ) + y * I).im| ≤ c := fun t => by simpa using hyc
    have hS' : ∀ t : ℝ, S (t + y * I) ≠ 0 := fun t => hSne _ (hne0 t y hy) (him t)
    have hT' : ∀ t : ℝ, T (t + y * I) ≠ 0 := fun t => hTne _ (hne0 t y hy) (him t)
    have hSc : Continuous fun t : ℝ => S (t + y * I) := by simp only [S]; fun_prop
    have hTc : Continuous fun t : ℝ => T (t + y * I) := by simp only [T]; fun_prop
    have hec : Continuous fun t : ℝ => e (t + y * I) := by simp only [e]; fun_prop
    have hSi : ∀ t : ℝ, ‖(S (t + y * I))⁻¹‖ ≤ |Real.sin (π * y)|⁻¹ / Real.cosh (π * t) :=
      fun t => by
        have := Real.cosh_pos (π * t)
        refine (norm_inv_le_of_le (by positivity) (hnormS t y).1).trans (le_of_eq ?_)
        rw [mul_inv, div_eq_mul_inv]
    have hTi : ∀ t : ℝ, ‖(T (t + y * I))⁻¹‖ ≤ |Real.sin (π * ħ * y)|⁻¹ := fun t =>
      norm_inv_le_of_le hτ (le_trans (le_mul_of_one_le_right hτ.le (Real.one_le_cosh _))
        (hnormT t y).1)
    have hch : ∀ t : ℝ, 1 ≤ Real.cosh (π * t) := fun t => Real.one_le_cosh _
    have hqc : Continuous fun t : ℝ => qlIntegrand ħ x (t + y * I) := by
      rw [show (fun t : ℝ => qlIntegrand ħ x (t + y * I)) = fun t : ℝ =>
        e (t + y * I) * (S (t + y * I))⁻¹ * (T (t + y * I))⁻¹ from funext fun t => hqe _]
      exact (hec.mul (hSc.inv₀ hS')).mul (hTc.inv₀ hT')
    refine ⟨integrable_of_le_sech hqc
      (Real.exp (y * x) * |Real.sin (π * y)|⁻¹ * |Real.sin (π * ħ * y)|⁻¹)
      fun t => ?_, integrable_of_le_sech (continuous_const.mul ((hSc.inv₀ hS').pow 2))
      (ħ⁻¹ * |Real.sin (π * y)|⁻¹ ^ 2) fun t => ?_,
      integrable_of_le_sech (hSc.inv₀ hS') _ hSi⟩
    · rw [hqe, norm_mul, norm_mul, hnorme]
      have h1 := hSi t; have h2 := hTi t
      have := Real.cosh_pos (π * t)
      calc Real.exp (y * x) * ‖(S (t + y * I))⁻¹‖ * ‖(T (t + y * I))⁻¹‖
          ≤ Real.exp (y * x) * (|Real.sin (π * y)|⁻¹ / Real.cosh (π * t)) *
            |Real.sin (π * ħ * y)|⁻¹ := by gcongr
        _ = _ := by ring
    · rw [norm_mul, norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hħ.le]
      have h1 := hSi t
      have := Real.cosh_pos (π * t)
      have h3 : (|Real.sin (π * y)|⁻¹ / Real.cosh (π * t)) ^ 2 ≤
          |Real.sin (π * y)|⁻¹ ^ 2 / Real.cosh (π * t) := by
        rw [div_pow]; gcongr; nlinarith [hch t]
      calc ħ⁻¹ * ‖(S (t + y * I))⁻¹‖ ^ 2
            ≤ ħ⁻¹ * (|Real.sin (π * y)|⁻¹ / Real.cosh (π * t)) ^ 2 := by gcongr
        _ ≤ ħ⁻¹ * (|Real.sin (π * y)|⁻¹ ^ 2 / Real.cosh (π * t)) := by gcongr
        _ = _ := by ring
  have hcn : -c ≤ c := by linarith
  have hGv : ∀ r y : ℝ, 1 ≤ |r| → y ∈ Icc (-c) c → ‖G (r + y * I)‖ ≤
      (Real.exp (c * |x|) * ħ⁻¹ + ħ⁻¹ + ‖c₂‖) * |r|⁻¹ := by
    intro r y hr hy
    have hyc : |y| ≤ c := abs_le.2 hy
    have hp : ((r : ℂ) + y * I) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; rw [this] at hr; simp at hr; linarith
    have hr0 : 0 < |r| := by linarith
    rw [show G (r + y * I) = qlIntegrand ħ x (r + y * I) - (ħ : ℂ)⁻¹ * (S (r + y * I))⁻¹ ^ 2 -
      c₂ * (S (r + y * I))⁻¹ by rw [hdec _ hp (by simpa using hyc)]; ring, hqe]
    have hu : ‖(S (r + y * I))⁻¹‖ ≤ |r|⁻¹ := norm_inv_le_of_le hr0 (by
      refine le_trans ?_ ((abs_le_abs_sinh _).trans (hnormS r y).2)
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.two_le_pi])
    have hv : ‖(T (r + y * I))⁻¹‖ ≤ ħ⁻¹ := by
      refine norm_inv_le_of_le hħ (le_trans ?_ ((abs_le_abs_sinh _).trans (hnormT r y).2))
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hħ]
      nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left hr hħ.le]
    have he : ‖e (r + y * I)‖ ≤ Real.exp (c * |x|) := by
      rw [hnorme]; refine Real.exp_le_exp.2 ?_
      calc y * x ≤ |y * x| := le_abs_self _
        _ = |y| * |x| := abs_mul _ _
        _ ≤ c * |x| := by gcongr
    have hr1 : |r|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have hu0 := norm_nonneg (S (r + y * I))⁻¹
    have hi : ‖(ħ : ℂ)⁻¹‖ = ħ⁻¹ := by
      rw [norm_inv, norm_real, Real.norm_of_nonneg hħ.le]
    calc ‖e (r + y * I) * (S (r + y * I))⁻¹ * (T (r + y * I))⁻¹ -
          (ħ : ℂ)⁻¹ * (S (r + y * I))⁻¹ ^ 2 - c₂ * (S (r + y * I))⁻¹‖
        ≤ ‖e (r + y * I)‖ * ‖(S (r + y * I))⁻¹‖ * ‖(T (r + y * I))⁻¹‖ +
          ħ⁻¹ * ‖(S (r + y * I))⁻¹‖ ^ 2 + ‖c₂‖ * ‖(S (r + y * I))⁻¹‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
          · rw [norm_mul, norm_mul, norm_mul, norm_pow, hi]
          · rw [norm_mul]
      _ ≤ Real.exp (c * |x|) * |r|⁻¹ * ħ⁻¹ + ħ⁻¹ * (|r|⁻¹ * 1) + ‖c₂‖ * |r|⁻¹ := by
          rw [sq]
          gcongr
          · exact hu.trans (hr1.trans le_rfl) |>.trans (le_of_eq rfl) |> fun _ => hu.trans hr1
      _ = _ := by ring
  have hGI : ∀ y : ℝ, y ≠ 0 → |y| ≤ c → Integrable (fun t : ℝ => G (t + y * I)) ∧
      ∫ t : ℝ, G (t + y * I) = (∫ t : ℝ, qlIntegrand ħ x (t + y * I)) -
        (∫ t : ℝ, (ħ : ℂ)⁻¹ * (S (t + y * I))⁻¹ ^ 2) - c₂ * ∫ t : ℝ, (S (t + y * I))⁻¹ := by
    intro y hy hyc
    have hl := hline y hy hyc
    have hf : (fun t : ℝ => G (t + y * I)) = fun t : ℝ => qlIntegrand ħ x (t + y * I) -
        (ħ : ℂ)⁻¹ * (S (t + y * I))⁻¹ ^ 2 - c₂ * (S (t + y * I))⁻¹ := by
      funext t; rw [hdec _ (hne0 t y hy) (by simpa using hyc)]; ring
    rw [hf]
    refine ⟨(hl.1.sub hl.2.1).sub (hl.2.2.const_mul c₂), ?_⟩
    rw [← integral_const_mul, ← integral_sub hl.1 hl.2.1]
    exact integral_sub (hl.1.sub hl.2.1) (hl.2.2.const_mul c₂)
  have hcabs : |c| ≤ c := (abs_of_pos hc).le
  have hcabs' : |-c| ≤ c := by rw [abs_neg]; exact hcabs
  have hstrip := integral_line_eq_of_strip (F := G) hcn
    (fun z hz => by
      have hzi : |z.im| ≤ c := abs_le.2 hz
      exact (hZd z).div (by fun_prop) (mul_ne_zero (mul_ne_zero hħ0
        (pow_ne_zero 2 (hS₁ne z hzi))) (hT₁ne z hzi)))
    (hGI (-c) (neg_ne_zero.2 hc.ne') hcabs').1 (hGI c hc.ne' hcabs).1
    (fun R => (Real.exp (c * |x|) * ħ⁻¹ + ħ⁻¹ + ‖c₂‖) * R⁻¹)
    (by simpa using tendsto_inv_atTop_zero.const_mul (Real.exp (c * |x|) * ħ⁻¹ + ħ⁻¹ + ‖c₂‖))
    (fun R hR y hy => by
      have h1 := hGv R y (hR.trans (le_abs_self R)) hy
      have h2 := hGv (-R) y (by rw [abs_neg]; exact hR.trans (le_abs_self R)) hy
      rw [abs_of_pos (by linarith : (0 : ℝ) < R)] at h1
      rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < R), ofReal_neg] at h2
      exact ⟨h1, h2⟩)
  have key : ∀ t : ℝ, S (t + ((-c : ℝ) : ℂ) * I) = -S (((-t : ℝ) : ℂ) + c * I) := fun t => by
    simp only [S]; rw [← sinh_neg]; congr 1; push_cast; ring
  have hK : ∫ t : ℝ, (ħ : ℂ)⁻¹ * (S (t + ((-c : ℝ) : ℂ) * I))⁻¹ ^ 2 =
      ∫ t : ℝ, (ħ : ℂ)⁻¹ * (S (t + c * I))⁻¹ ^ 2 := by
    rw [← integral_neg_eq_self (fun t : ℝ => (ħ : ℂ)⁻¹ * (S (t + c * I))⁻¹ ^ 2)]
    congr 1; funext t; rw [key, inv_neg, neg_sq]
  have hL : ∫ t : ℝ, (S (t + ((-c : ℝ) : ℂ) * I))⁻¹ = -∫ t : ℝ, (S (t + c * I))⁻¹ := by
    rw [← integral_neg_eq_self (fun t : ℝ => (S (t + c * I))⁻¹), ← integral_neg]
    congr 1; funext t; rw [key, inv_neg]
  have hLp : ∫ t : ℝ, (S (t + c * I))⁻¹ = -I := integral_inv_sinh_line hc hc1
  have ep := (hGI c hc.ne' hcabs).2
  have em := (hGI (-c) (neg_ne_zero.2 hc.ne') hcabs').2
  rw [hK, hL, hLp] at em
  rw [hLp] at ep
  rw [hc₂def] at ep em
  linear_combination (-1 : ℂ) * ep + em - hstrip + (2 * x / (π * ħ)) * I_sq

open Real in
/-- Antisymmetry `φ^ħ(x) − φ^ħ(−x) = x` for `ħ > 0`, `x` real: the residue at the double pole
`p = 0`, which the contour passes above (false for the contour below it).
Catalogue: qt-def-faddeev-s-quantum-dilogarithm. -/
theorem quantumLog_sub_quantumLog_neg {ħ : ℝ} (hħ : 0 < ħ) (x : ℝ) :
    quantumLog ħ x - quantumLog ħ (-x) = x := by
  set c := min 1 ħ⁻¹ / 2 with hcdef
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 := by have := min_le_left 1 ħ⁻¹; linarith
  have hcħ : ħ * c ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 ħ⁻¹) hħ.le
    rw [mul_inv_cancel₀ hħ.ne'] at this
    rw [hcdef]; linarith
  rw [quantumLog_eq_integral, quantumLog_eq_integral, ← hcdef, integral_qlIntegrand_neg,
    ← mul_sub, integral_qlIntegrand_sub hħ hc hc1 hcħ x]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hħ0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  field_simp

end Antisymmetry

namespace BonahonWongConstants

variable (c : BonahonWongConstants)

/-- `q = A⁻²`, i.e. `A² q = 1`.
Catalogue: qt-not-constants-q-a. -/
theorem A_sq_mul_q : c.A ^ 2 * c.q = 1 := by
  simp only [A, q]; group

/-- For `q` a primitive `N`-th root of unity with `N` odd, `ε = ±1` (stated as `ε² = 1`) and
`ι² = ε⁻¹` (stated as `ι² ε = 1`).
Catalogue: qt-not-constants-q-a. -/
theorem ε_sq_and_ι_sq (hq : IsPrimitiveRoot c.q c.N) (hodd : Odd c.N) :
    c.ε ^ 2 = 1 ∧ c.ι ^ 2 * c.ε = 1 := by
  have h4 : c.ω ^ (4 * c.N) = 1 := by rw [pow_mul]; exact hq.pow_eq_one
  have hA : c.A ^ (2 * c.N) = 1 := by
    rw [A, ← pow_mul, inv_pow, show 2 * (2 * c.N) = 4 * c.N by ring, h4, inv_one]
  refine ⟨?_, ?_⟩
  · rw [ε, ← pow_mul, show c.N ^ 2 * 2 = 2 * c.N * c.N by ring, pow_mul, hA, one_pow]
  · simp only [ι, ε, A]; group

open Real in
/-- The weak hypothesis alone does not give `ε = ±1`: `ω = e^{iπ/4}`, `N = 1` (`q² = 1`,
`q = -1`) has `ε = -i`.
Catalogue: qt-not-constants-q-a. -/
theorem exists_ε_eq_neg_I : ∃ c : BonahonWongConstants, c.N = 1 ∧ (c.ε : ℂ) = -I := by
  have h8 : exp (π / 4 * I) ^ 8 = 1 := by
    rw [← exp_nat_mul, show ((8 : ℕ) : ℂ) * (π / 4 * I) = 2 * π * I by push_cast; ring,
      exp_two_pi_mul_I]
  refine ⟨⟨Units.mk0 _ (exp_ne_zero (π / 4 * I)), 1, IsPrimitiveRoot.one_right_iff.2 ?_⟩, rfl, ?_⟩
  · exact Units.ext (by simpa using h8)
  · simp only [ε, A, one_pow, pow_one, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    rw [inv_pow, ← exp_nat_mul, show ((2 : ℕ) : ℂ) * (π / 4 * I) = π / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I, inv_I]

open Real in
/-- Bonahon–Wong's constants at a root of unity under the strong hypothesis: `ω = e^{2πi/12}`,
`N = 3`, so `q = ω⁴ = e^{2πi/3}` is a primitive cube root of unity (`cubeRoot_q`),
`A = e^{-πi/3}` and `q² = ω⁸` is a primitive cube root of unity. -/
def cubeRoot : BonahonWongConstants where
  ω := Units.mk0 (exp (2 * π * I / 12)) (exp_ne_zero _)
  N := 3
  isPrimitiveRoot := by
    have h4 := (isPrimitiveRoot_exp 12 (by norm_num)).pow (a := 4) (b := 3) (by norm_num) rfl
    have h8 := h4.pow_of_coprime 2 (by norm_num)
    rw [← pow_mul] at h8
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa using h8

open Real in
/-- `cubeRoot` satisfies the strong hypothesis: `q` is a primitive `3`-rd root of unity.
Catalogue: qt-not-constants-q-a. -/
theorem cubeRoot_q : IsPrimitiveRoot cubeRoot.q 3 := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  simpa [q, cubeRoot] using
    (isPrimitiveRoot_exp 12 (by norm_num)).pow (a := 4) (b := 3) (by norm_num) rfl

end BonahonWongConstants

open Real in
/-- The equilateral triangle `(e^{iπ/3}, 1, 0)`, labelled clockwise, has shape `e^{iπ/3}` at `0`.
Catalogue: qt-def-shape-parameter-modulus-of-a-euclidean-triangle-at-a-vertex. -/
theorem triangleShape_equilateral :
    triangleShape (exp (π / 3 * I)) 1 0 = exp (π / 3 * I) := by
  simp [triangleShape]

/-- The shape at the next vertex: `z(u) = 1/(1 − z(v))`.
Catalogue: qt-def-shape-parameter-modulus-of-a-euclidean-triangle-at-a-vertex. -/
theorem triangleShape_next {t u v : ℂ} (huv : u ≠ v) :
    triangleShape v t u = 1 / (1 - triangleShape t u v) := by
  simp only [triangleShape]
  rw [one_sub_div (sub_ne_zero.2 huv), show u - v - (t - v) = u - t by ring, one_div_div,
    ← neg_sub u v, ← neg_sub u t, neg_div_neg_eq]

/-- `z(v) z(t) z(u) = −1` for a nondegenerate triangle.
Catalogue: qt-def-shape-parameter-modulus-of-a-euclidean-triangle-at-a-vertex. -/
theorem triangleShape_prod {t u v : ℂ} (htu : t ≠ u) (huv : u ≠ v) (htv : t ≠ v) :
    triangleShape t u v * triangleShape u v t * triangleShape v t u = -1 := by
  have h1 : t - u ≠ 0 := sub_ne_zero.2 htu
  have h2 : u - v ≠ 0 := sub_ne_zero.2 huv
  have h3 : v - t ≠ 0 := sub_ne_zero.2 htv.symm
  simp only [triangleShape]
  field_simp
  ring

end Complex

namespace QuantumTeichmuller

/-- Tropically (`φ = max · 0` on `ℤ`, the `ħ → 0` scaling limit) five flips return all seven
edges: the pentagon.
Catalogue: qt-con-iterated-flip-sequence-of-quantum-torus-generators-around-a. -/
theorem pentagonFlipSequence_tropical_five :
    pentagonFlipSequence (fun x : ℤ => max x 0) ⟨3, -1, 4, 1, -5, 1, 2⟩ 5 =
      ⟨3, -1, 4, 1, -5, 1, 2⟩ := by
  decide

/-- Tropical five-periodicity for every labelling of the seven edges.
Catalogue: qt-con-iterated-flip-sequence-of-quantum-torus-generators-around-a. -/
theorem pentagonFlipSequence_tropical_five_all (e : PentagonEdges ℤ) :
    pentagonFlipSequence (fun x : ℤ => max x 0) e 5 = e := by
  obtain ⟨a, b, c, d, f, x, y⟩ := e
  simp only [pentagonFlipSequence, Function.iterate_succ_apply', Function.iterate_zero_apply,
    PentagonEdges.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- For `φ = 0` five flips are not the identity (on `X = 1`, all other edges `0`): the
five-periodicity depends on `φ`.
Catalogue: qt-con-iterated-flip-sequence-of-quantum-torus-generators-around-a. -/
theorem pentagonFlipSequence_zero_five_ne :
    pentagonFlipSequence (fun _ : ℤ => 0) ⟨0, 0, 0, 0, 0, 1, 0⟩ 5 ≠ ⟨0, 0, 0, 0, 0, 1, 0⟩ := by
  decide

/-- Classically (`q = 1`, `φ(x) = log(1 + eˣ)` on `ℝ`) the flip relation (17) reads
`U_{i+2} U_i = 1 + U_{i+1}`.
Catalogue: qt-con-exponentiated-generators-u-i-i-of-the-pentagon-recursion. -/
theorem flipExpGenerator_lyness (e₀ : PentagonEdges ℝ) (i : ℕ) :
    flipExpGenerator (fun x => Real.log (1 + Real.exp x)) e₀ (i + 2) *
        flipExpGenerator (fun x => Real.log (1 + Real.exp x)) e₀ i =
      1 + flipExpGenerator (fun x => Real.log (1 + Real.exp x)) e₀ (i + 1) := by
  have h : ∀ a u : ℝ, Real.exp (-(-a - Real.log (1 + Real.exp (-u)))) * Real.exp (-a) =
      1 + Real.exp (-u) := fun a u => by
    rw [← Real.exp_add, show -(-a - Real.log (1 + Real.exp (-u))) + -a =
      Real.log (1 + Real.exp (-u)) by ring, Real.exp_log (by positivity)]
  simp only [flipExpGenerator, pentagonFlipSequence, Function.iterate_succ_apply']
  rw [← Real.exp_eq_exp_ℝ]
  exact h _ _

/-- Classically, `Ũ_i = U_i^{1/ħ}`.
Catalogue: qt-con-exponentiated-generators-u-i-i-of-the-pentagon-recursion. -/
theorem flipExpGeneratorDual_eq_rpow (ħ : ℝ) (φ : ℝ → ℝ) (e₀ : PentagonEdges ℝ) (i : ℕ) :
    flipExpGeneratorDual ħ φ e₀ i = flipExpGenerator φ e₀ i ^ ħ⁻¹ := by
  simp only [flipExpGeneratorDual, flipExpGenerator, smul_eq_mul]
  rw [← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

/-- The generic labelling of the seven edges of Chekhov–Fock's Figure 1: `A, B, C, D, E, X, Y`
are seven independent generators `x₀, …, x₆` of `ℝ[x₀, …, x₆]`, the (classical, `ħ = 0`)
coordinate ring of the seven shear coordinates; every labelling in a commutative `ℝ`-algebra is
its image (`genericEdges_aeval`). -/
def genericEdges : PentagonEdges (MvPolynomial (Fin 7) ℝ) :=
  ⟨.X 0, .X 1, .X 2, .X 3, .X 4, .X 5, .X 6⟩

/-- `genericEdges` is universal: evaluating at the entries of `e` returns `e`.
Catalogue: qt-con-iterated-flip-sequence-of-quantum-torus-generators-around-a. -/
theorem genericEdges_aeval {S : Type*} [CommRing S] [Algebra ℝ S] (e : PentagonEdges S) :
    let f := MvPolynomial.aeval (R := ℝ) ![e.A, e.B, e.C, e.D, e.E, e.X, e.Y];
    (⟨f genericEdges.A, f genericEdges.B, f genericEdges.C, f genericEdges.D,
      f genericEdges.E, f genericEdges.X, f genericEdges.Y⟩ : PentagonEdges S) = e := by
  simp [genericEdges]

end QuantumTeichmuller

namespace ClusterEnsemble

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `σ_ij f = f ∘ (i j)` almost everywhere.
Catalogue: qt-not-the-operator-ki-j-attached-to-a-pair-of-directions. -/
theorem swapL2_ae (i j : I) (f : Lp ℂ 2 (volume : Measure (I → ℝ))) :
    swapL2 i j f =ᵐ[volume] fun x => f (x ∘ Equiv.swap i j) :=
  Lp.coeFn_compMeasurePreserving f _

/-- `σ_ii = 1`.
Catalogue: qt-not-the-operator-ki-j-attached-to-a-pair-of-directions. -/
theorem swapL2_self (i : I) (f : Lp ℂ 2 (volume : Measure (I → ℝ))) : swapL2 i i f = f :=
  Lp.ext ((swapL2_ae i i f).trans (.of_forall fun x => by simp [Equiv.swap_self]))

omit [DecidableEq I] in
/-- Composition along a measure-preserving map equal to `id` is the identity. -/
theorem compMeasurePreserving_eq_self (f : (I → ℝ) → (I → ℝ))
    (hf : MeasurePreserving f volume volume) (hid : f = id)
    (g : Lp ℂ 2 (volume : Measure (I → ℝ))) : Lp.compMeasurePreserving f hf g = g := by
  subst hid
  exact Lp.compMeasurePreserving_id_apply g

/-- `σ_ij` is an involution: `σ_ij (σ_ij f) = f`.
Catalogue: qt-not-the-operator-ki-j-attached-to-a-pair-of-directions. -/
theorem swapL2_involutive (i j : I) (f : Lp ℂ 2 (volume : Measure (I → ℝ))) :
    swapL2 i j (swapL2 i j f) = f := by
  unfold swapL2
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply compMeasurePreserving_eq_self
  funext x k
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

/-- The seed on `Fin 2` with `ε = 0`, multipliers `d = (1, 2)`. -/
def seedOneTwo : Seed (Fin 2) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := ![1, 2]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The 2-adic valuation `ℚˣ → ℤ`, additively. -/
def val2 : Additive ℚˣ →+ ℤ where
  toFun u := padicValRat 2 (u.toMul : ℚ)
  map_zero' := by simp
  map_add' u v := by
    simp only [toMul_add, Units.val_mul]
    exact padicValRat.mul (Units.ne_zero _) (Units.ne_zero _)

/-- With `A = X = (1, 2) ∈ (ℚˣ)²` and `d = (1, 2)`, the pairing `v₂ ⊗ v₂` of `P` is
`1·0·0 + 2·1·1 = 2`: the multipliers enter.
Catalogue: qt-con-casimir-element-p-i-associated-to-a-seed. -/
theorem casimir_val2 :
    TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ val2.toIntLinearMap val2.toIntLinearMap)
      (seedOneTwo.casimir ![1, Units.mk0 2 two_ne_zero] ![1, Units.mk0 2 two_ne_zero]) = 2 := by
  have h2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  simp [Seed.casimir, Fin.sum_univ_two, val2, seedOneTwo, h2]

/-- The seed on `Fin 2` with `ε = 0`, multipliers `d = (1, 1)`. -/
def seedOneOne : Seed (Fin 2) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := ![1, 1]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew _ _ := by simp
/-- With `d = (1, 1)`, `A = (2, 1)`, `X = (1, 2)`, the pairing `v₂ ⊗ v₂` of `P` is
`v₂(2)·v₂(1) + v₂(1)·v₂(2) = 0`: only `A_i ⊗ X_i` of equal index enter (all cross pairs would
give `1`).
Catalogue: qt-con-casimir-element-p-i-associated-to-a-seed. -/
theorem casimir_val2_index :
    TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ val2.toIntLinearMap val2.toIntLinearMap)
      (seedOneOne.casimir ![Units.mk0 2 two_ne_zero, 1] ![1, Units.mk0 2 two_ne_zero]) = 0 := by
  simp [Seed.casimir, Fin.sum_univ_two, val2, seedOneOne]

end ClusterEnsemble

namespace OnePoint

/-- Every modular transformation `x ↦ M • x`, `M ∈ SL₂(ℤ)`, lies in `T` (no breakpoints).
Catalogue: qt-con-thompson-group. -/
theorem mobius_mem_thompsonT (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    MulAction.toPerm (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) M)) ∈ thompsonT := by
  unfold thompsonT
  exact Subgroup.subset_closure
    ⟨∅, fun _ _ _ => ⟨M, fun _ _ _ => rfl⟩, fun _ _ _ => ⟨M, rfl, fun _ _ => rfl⟩⟩

/-- The flip rotates the quadrilateral `(−1, 0, 1, ∞)`: `−1 ↦ 0 ↦ 1 ↦ ∞ ↦ −1`.
Catalogue: qt-con-thompson-group-f-or-t-presented-by-flips-of-the-farey-triang. -/
theorem fareyFlip_quadrilateral :
    fareyFlip ((-1 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
      fareyFlip ((0 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) ∧
      fareyFlip ((1 : ℚ) : OnePoint ℚ) = ∞ ∧ fareyFlip ∞ = ((-1 : ℚ) : OnePoint ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fareyFlip]
  norm_num

/-- A Farey orbit of order four off the quadrilateral: `1/2 ↦ 2 ↦ −2 ↦ −1/2 ↦ 1/2`.
Catalogue: qt-con-thompson-group-f-or-t-presented-by-flips-of-the-farey-triang. -/
theorem fareyFlip_orbit :
    fareyFlip ((1 / 2 : ℚ) : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) ∧
      fareyFlip ((2 : ℚ) : OnePoint ℚ) = ((-2 : ℚ) : OnePoint ℚ) ∧
      fareyFlip ((-2 : ℚ) : OnePoint ℚ) = ((-1 / 2 : ℚ) : OnePoint ℚ) ∧
      fareyFlip ((-1 / 2 : ℚ) : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fareyFlip] <;> norm_num

section FareyFlipPerm

open Matrix

/-- The Möbius action of `SL₂(ℤ)` on `P¹(ℚ)`. -/
abbrev sl2Act (M : SpecialLinearGroup (Fin 2) ℤ) : Equiv.Perm (OnePoint ℚ) :=
  MulAction.toPerm (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℚ) M))

/-- `M • w` for `w ∈ ℚ`. -/
theorem sl2Act_coe (M : SpecialLinearGroup (Fin 2) ℤ) (w : ℚ) :
    sl2Act M w = if (M 1 0 : ℚ) * w + M 1 1 = 0 then ∞
      else (((M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1) : ℚ) : OnePoint ℚ) := by
  simp [sl2Act, MulAction.toPerm_apply, smul_some_eq_ite]

/-- `M • ∞`. -/
theorem sl2Act_infty (M : SpecialLinearGroup (Fin 2) ℤ) :
    sl2Act M ∞ = if (M 1 0 : ℚ) = 0 then ∞ else (((M 0 0 : ℚ) / M 1 0 : ℚ) : OnePoint ℚ) := by
  simp [sl2Act, MulAction.toPerm_apply, smul_infty_eq_ite]

/-- The action is multiplicative. -/
theorem sl2Act_mul (M N : SpecialLinearGroup (Fin 2) ℤ) :
    sl2Act (M * N) = sl2Act M * sl2Act N := by
  ext x; simp [sl2Act, mul_smul]

/-- The matrix `!![a, b; c, d]` of determinant one. -/
def sl2 (a b c d : ℤ) (h : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![a, b; c, d], by simpa [det_fin_two] using h⟩

/-- `sl2 a b c d • w`. -/
theorem sl2Act_sl2_coe {a b c d : ℤ} (h : a * d - b * c = 1) (w : ℚ) :
    sl2Act (sl2 a b c d h) w = if (c : ℚ) * w + d = 0 then ∞
      else (((a * w + b) / (c * w + d) : ℚ) : OnePoint ℚ) := by
  rw [sl2Act_coe]; rfl

/-- `sl2 a b c d • ∞`. -/
theorem sl2Act_sl2_infty {a b c d : ℤ} (h : a * d - b * c = 1) :
    sl2Act (sl2 a b c d h) ∞ = if (c : ℚ) = 0 then ∞ else (((a : ℚ) / c : ℚ) : OnePoint ℚ) := by
  rw [sl2Act_infty]; rfl

/-- The inverse of `fareyFlip`. -/
def fareyFlipInv (x : OnePoint ℚ) : OnePoint ℚ :=
  x.elim ((1 : ℚ) : OnePoint ℚ) fun s =>
    if s = -1 then ∞ else if s < -1 then ((s / (1 + s) : ℚ) : OnePoint ℚ)
    else if s ≤ 0 then ((-1 / (1 + s) : ℚ) : OnePoint ℚ)
    else if s ≤ 1 then ((s - 1 : ℚ) : OnePoint ℚ) else ((1 - s⁻¹ : ℚ) : OnePoint ℚ)

/-- `fareyFlipInv` is a left inverse. -/
theorem fareyFlipInv_fareyFlip (x : OnePoint ℚ) : fareyFlipInv (fareyFlip x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [fareyFlip, fareyFlipInv]
  | coe t =>
    simp only [fareyFlip, OnePoint.elim_some]
    split_ifs with h1 h2 h3 h4
    · have ht : t ≠ 0 := by linarith
      have hi : -1 ≤ t⁻¹ ∧ t⁻¹ < 0 := ⟨by rw [le_inv_of_neg (by norm_num) (by linarith)]; simpa,
        inv_lt_zero.2 (by linarith)⟩
      simp only [fareyFlipInv, OnePoint.elim_some]
      rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      congr 1; field_simp; ring
    · simp only [fareyFlipInv, OnePoint.elim_some]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      congr 1; ring
    · subst h3; simp [fareyFlipInv]
    · have h1t : 0 < 1 - t := by linarith
      have hi : 1 < (1 - t)⁻¹ := by
        rw [lt_inv_comm₀ one_pos h1t]; simp; linarith
      simp only [fareyFlipInv, OnePoint.elim_some]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      congr 1; simp
    · have h1t : 1 - t < 0 := by
        rcases lt_or_gt_of_ne h3 with h | h
        · exact absurd h h4
        · linarith
      have hq : t / (1 - t) < -1 := by rw [div_lt_iff_of_neg h1t]; linarith
      simp only [fareyFlipInv, OnePoint.elim_some]
      rw [if_neg (by linarith), if_pos hq]
      congr 1; field_simp; ring

/-- `fareyFlipInv` is a right inverse. -/
theorem fareyFlip_fareyFlipInv (x : OnePoint ℚ) : fareyFlip (fareyFlipInv x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [fareyFlip, fareyFlipInv]; norm_num
  | coe s =>
    simp only [fareyFlipInv, OnePoint.elim_some]
    split_ifs with h1 h2 h3 h4
    · subst h1; simp [fareyFlip]
    · have hs : 1 + s < 0 := by linarith
      have hq : 1 < s / (1 + s) := by rw [lt_div_iff_of_neg hs]; linarith
      simp only [fareyFlip, OnePoint.elim_some]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      have : (1 : ℚ) + s ≠ 0 := hs.ne
      congr 1; field_simp; ring
    · have hs : 0 < 1 + s := by
        rcases lt_or_gt_of_ne h1 with h | h
        · exact absurd h h2
        · linarith
      have hq : -1 / (1 + s) ≤ -1 := by rw [div_le_iff₀ hs]; linarith
      simp only [fareyFlip, OnePoint.elim_some]
      rw [if_pos hq]
      congr 1; field_simp; ring
    · simp only [fareyFlip, OnePoint.elim_some]
      rw [if_neg (by linarith), if_pos (by linarith)]
      congr 1; ring
    · have hs : 0 < s := by linarith
      simp only [fareyFlip, OnePoint.elim_some]
      have hi : 0 < s⁻¹ ∧ s⁻¹ < 1 := ⟨inv_pos.2 hs, inv_lt_one_of_one_lt₀ (by linarith)⟩
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      congr 1; simp

/-- The Farey flip as a permutation of `P¹(ℚ)`. -/
def fareyFlipPerm : Equiv.Perm (OnePoint ℚ) where
  toFun := fareyFlip
  invFun := fareyFlipInv
  left_inv := fareyFlipInv_fareyFlip
  right_inv := fareyFlip_fareyFlipInv

/-- On `[-∞, -1]` (with `∞`) the flip is `x ↦ -1 - 1/x`. -/
theorem fareyFlip_eq_piece₁ {v : OnePoint ℚ} (hv : ∀ t : ℚ, v = t → t ≤ -1) :
    fareyFlip v = sl2Act (sl2 (-1) (-1) 1 0 (by norm_num)) v := by
  induction v using OnePoint.rec with
  | infty => rw [sl2Act_sl2_infty]; simp [fareyFlip]
  | coe t =>
    have ht := hv t rfl
    rw [sl2Act_sl2_coe]
    simp only [fareyFlip, OnePoint.elim_some, if_pos ht]
    rw [if_neg (by push_cast; linarith)]
    have ht0 : t ≠ 0 := by linarith
    congr 1; push_cast; simp only [add_zero]; field_simp; ring

/-- On `[-1, 0]` the flip is `x ↦ x + 1`. -/
theorem fareyFlip_eq_piece₂ {t : ℚ} (h1 : -1 ≤ t) (h2 : t ≤ 0) :
    fareyFlip t = sl2Act (sl2 1 1 0 1 (by norm_num)) t := by
  rw [sl2Act_sl2_coe]
  simp only [fareyFlip, OnePoint.elim_some]
  rcases h1.lt_or_eq with h1 | h1
  · rw [if_neg (by linarith), if_pos h2]; norm_num
  · subst h1; norm_num

/-- On `[0, 1]` the flip is `x ↦ 1/(1 - x)`. -/
theorem fareyFlip_eq_piece₃ {t : ℚ} (h1 : 0 ≤ t) (h2 : t ≤ 1) :
    fareyFlip t = sl2Act (sl2 0 1 (-1) 1 (by norm_num)) t := by
  rw [sl2Act_sl2_coe]
  simp only [fareyFlip, OnePoint.elim_some]
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · rw [if_neg (by linarith), if_neg (by linarith), if_neg h2.ne, if_pos h2,
        if_neg (by push_cast; linarith)]
      congr 1; push_cast; ring
    · subst h2; norm_num
  · subst h1; norm_num

/-- On `[1, ∞]` the flip is `x ↦ x/(1 - x)`. -/
theorem fareyFlip_eq_piece₄ {v : OnePoint ℚ} (hv : ∀ t : ℚ, v = t → 1 ≤ t) :
    fareyFlip v = sl2Act (sl2 1 0 (-1) 1 (by norm_num)) v := by
  induction v using OnePoint.rec with
  | infty => rw [sl2Act_sl2_infty]; simp [fareyFlip]
  | coe t =>
    have ht := hv t rfl
    rw [sl2Act_sl2_coe]
    simp only [fareyFlip, OnePoint.elim_some]
    rcases ht.lt_or_eq with ht | ht
    · rw [if_neg (by linarith), if_neg (by linarith), if_neg ht.ne', if_neg (by linarith),
        if_neg (by push_cast; linarith)]
      congr 1; push_cast; field_simp; ring
    · subst ht; norm_num

/-- `x ↦ (3x - 1)/(1 - 2x)`, the inverse of `x ↦ (x + 1)/(2x + 3)`. -/
theorem sl2Act_conj_inv (w : ℚ) : sl2Act (sl2 3 (-1) (-2) 1 (by norm_num)) w =
    if w = 1 / 2 then ∞ else (((3 * w - 1) / (1 - 2 * w) : ℚ) : OnePoint ℚ) := by
  rw [sl2Act_sl2_coe]
  by_cases hw : w = 1 / 2
  · subst hw; norm_num
  · rw [if_neg (by push_cast; intro h; apply hw; linarith), if_neg hw]
    congr 1; push_cast; ring

/-- The Farey flip lies in Thompson's group `T`: conjugated by `x ↦ (x + 1)/(2x + 3)` it has the
rational breakpoints `0, 1/3, 2/5, 1/2` and is a generator.
Catalogue: qt-con-thompson-group. -/
theorem fareyFlipPerm_mem_thompsonT : fareyFlipPerm ∈ thompsonT := by
  set C := sl2 1 1 2 3 (by norm_num)
  set D := sl2 3 (-1) (-2) 1 (by norm_num)
  have hDC : sl2Act D * sl2Act C = 1 := by
    rw [← sl2Act_mul, show D * C = 1 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    ext x; simp [sl2Act]
  have hC : ∀ M, sl2Act M ∈ thompsonT := mobius_mem_thompsonT
  have key : ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (w : OnePoint ℚ),
      fareyFlip (sl2Act D w) = sl2Act M (sl2Act D w) →
      (sl2Act C * fareyFlipPerm * sl2Act D) w = sl2Act (C * M * D) w := by
    intro M w h
    simp only [sl2Act_mul, Equiv.Perm.mul_apply]
    exact congrArg (sl2Act C) h
  have p₁ : ∀ w : ℚ, (w ≤ 0 ∨ 1 / 2 ≤ w) → (sl2Act C * fareyFlipPerm * sl2Act D) w =
      sl2Act (C * sl2 (-1) (-1) 1 0 (by norm_num) * D) w := fun w hw => key _ _ <|
    fareyFlip_eq_piece₁ fun t ht => by
      rw [sl2Act_conj_inv] at ht
      split_ifs at ht with h
      · exact absurd ht.symm (OnePoint.coe_ne_infty t)
      · rw [← OnePoint.coe_eq_coe.1 ht]
        rcases hw with hw | hw
        · rw [div_le_iff₀ (by linarith)]; linarith
        · rw [div_le_iff_of_neg (by
            rcases hw.lt_or_eq with h' | h'
            · linarith
            · exact absurd h'.symm h)]; linarith
  have p₂ : ∀ w : ℚ, 0 ≤ w → w ≤ 1 / 3 → (sl2Act C * fareyFlipPerm * sl2Act D) w =
      sl2Act (C * sl2 1 1 0 1 (by norm_num) * D) w := fun w h1 h2 => key _ _ <| by
    rw [sl2Act_conj_inv, if_neg (by intro h; linarith)]
    exact fareyFlip_eq_piece₂ (by rw [le_div_iff₀ (by linarith)]; linarith)
      (by rw [div_le_iff₀ (by linarith)]; linarith)
  have p₃ : ∀ w : ℚ, 1 / 3 ≤ w → w ≤ 2 / 5 → (sl2Act C * fareyFlipPerm * sl2Act D) w =
      sl2Act (C * sl2 0 1 (-1) 1 (by norm_num) * D) w := fun w h1 h2 => key _ _ <| by
    rw [sl2Act_conj_inv, if_neg (by intro h; linarith)]
    exact fareyFlip_eq_piece₃ (by apply div_nonneg <;> linarith)
      (by rw [div_le_iff₀ (by linarith)]; linarith)
  have p₄ : ∀ w : ℚ, 2 / 5 ≤ w → w ≤ 1 / 2 → (sl2Act C * fareyFlipPerm * sl2Act D) w =
      sl2Act (C * sl2 1 0 (-1) 1 (by norm_num) * D) w := fun w h1 h2 => key _ _ <|
    fareyFlip_eq_piece₄ fun t ht => by
      rw [sl2Act_conj_inv] at ht
      split_ifs at ht with h
      · exact absurd ht.symm (OnePoint.coe_ne_infty t)
      · rw [← OnePoint.coe_eq_coe.1 ht, le_div_iff₀ (by
          rcases h2.lt_or_eq with h' | h'
          · linarith
          · exact absurd h' h)]; linarith
  have hg : sl2Act C * fareyFlipPerm * sl2Act D ∈ thompsonT := by
    unfold thompsonT
    refine Subgroup.subset_closure ⟨{0, 1 / 3, 2 / 5, 1 / 2}, fun x y hxy => ?_,
      fun x y hxy => ?_⟩
    · have h0 := hxy 0 (by simp)
      have h1 := hxy (1 / 3) (by simp)
      have h2 := hxy (2 / 5) (by simp)
      have h3 := hxy (1 / 2) (by simp)
      by_cases hy0 : y ≤ 0
      · exact ⟨_, fun w _ hw => p₁ w (.inl (hw.trans hy0))⟩
      have hx0 : 0 ≤ x := h0.resolve_right hy0
      by_cases hy1 : y ≤ 1 / 3
      · exact ⟨_, fun w hw hw' => p₂ w (hx0.trans hw) (hw'.trans hy1)⟩
      have hx1 : 1 / 3 ≤ x := h1.resolve_right hy1
      by_cases hy2 : y ≤ 2 / 5
      · exact ⟨_, fun w hw hw' => p₃ w (hx1.trans hw) (hw'.trans hy2)⟩
      have hx2 : 2 / 5 ≤ x := h2.resolve_right hy2
      by_cases hy3 : y ≤ 1 / 2
      · exact ⟨_, fun w hw hw' => p₄ w (hx2.trans hw) (hw'.trans hy3)⟩
      exact ⟨_, fun w hw _ => p₁ w (.inr ((h3.resolve_right hy3).trans hw))⟩
    · have h0 := (hxy 0 (by simp)).1
      have h3 := (hxy (1 / 2) (by simp)).2
      refine ⟨C * sl2 (-1) (-1) 1 0 (by norm_num) * D, key _ _ <| fareyFlip_eq_piece₁
        fun t ht => ?_, fun w hw => p₁ w (hw.imp (fun h => h.trans h0) (fun h => h3.trans h))⟩
      rw [sl2Act_sl2_infty] at ht
      norm_num at ht
      rw [← ht]; norm_num
  have : fareyFlipPerm = sl2Act D * (sl2Act C * fareyFlipPerm * sl2Act D) * sl2Act C := by
    rw [show sl2Act D * (sl2Act C * fareyFlipPerm * sl2Act D) * sl2Act C =
      (sl2Act D * sl2Act C) * fareyFlipPerm * (sl2Act D * sl2Act C) by simp only [mul_assoc], hDC,
      one_mul, mul_one]
  rw [this]
  exact mul_mem (mul_mem (hC D) hg) (hC C)

end FareyFlipPerm

section NonMember

open Matrix Filter

/-- `SL₂(ℤ)` is transitive on `P¹(ℚ)`. -/
theorem exists_sl2Act_infty (y : OnePoint ℚ) :
    ∃ B : SpecialLinearGroup (Fin 2) ℤ, sl2Act B ∞ = y := by
  induction y using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe r =>
    obtain ⟨u, v, huv⟩ := Rat.isCoprime_num_den r
    refine ⟨sl2 r.num (-v) r.den u (by linear_combination huv), ?_⟩
    rw [sl2Act_sl2_infty, if_neg (by exact_mod_cast r.den_ne_zero)]
    congr 1; exact_mod_cast Rat.num_div_den r

/-- Two modular maps with the same value at `∞` differ along `n ↦ n` by a shift. -/
theorem sl2Act_natCast_of_infty {A B : SpecialLinearGroup (Fin 2) ℤ}
    (h : sl2Act A ∞ = sl2Act B ∞) :
    ∃ k : ℤ, ∀ n : ℤ,
      sl2Act A ((n : ℚ) : OnePoint ℚ) = sl2Act B (((n + k : ℤ) : ℚ) : OnePoint ℚ) := by
  set C := B⁻¹ * A with hCdef
  have hA : A = B * C := by rw [hCdef, mul_inv_cancel_left]
  have hC : sl2Act C ∞ = ∞ := by
    rw [hCdef, sl2Act_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← sl2Act_mul,
      inv_mul_cancel, sl2Act_infty]
    simp
  have hc : C 1 0 = 0 := by
    rw [sl2Act_infty] at hC
    split_ifs at hC with h0
    · exact_mod_cast h0
    · exact absurd hC (coe_ne_infty _)
  have hdet : C 0 0 * C 1 1 = 1 := by
    have := C.det_coe; rw [det_fin_two, hc] at this; linarith
  refine ⟨C 0 0 * C 0 1, fun n => ?_⟩
  rw [hA, sl2Act_mul, Equiv.Perm.mul_apply]
  congr 1
  rw [sl2Act_coe, hc]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [h1, h2]; norm_num
      try ring

/-- Far along every Farey ray `n ↦ A • n` (`n → +∞`), `g` agrees with any modular map
`B` taking `∞` to `g (A • ∞)`, up to an integer shift. -/
def ModularAtTop (g : Equiv.Perm (OnePoint ℚ)) : Prop :=
  ∀ A B : SpecialLinearGroup (Fin 2) ℤ, sl2Act B ∞ = g (sl2Act A ∞) →
    ∃ k : ℤ, ∀ᶠ n : ℤ in atTop,
      g (sl2Act A ((n : ℚ) : OnePoint ℚ)) = sl2Act B (((n + k : ℤ) : ℚ) : OnePoint ℚ)

/-- The permutations satisfying `ModularAtTop` form a subgroup. -/
def modularAtTop : Subgroup (Equiv.Perm (OnePoint ℚ)) where
  carrier := {g | ModularAtTop g}
  one_mem' A B h := by
    obtain ⟨k, hk⟩ := sl2Act_natCast_of_infty h.symm
    exact ⟨k, .of_forall hk⟩
  mul_mem' {g h} hg hh A C hC := by
    obtain ⟨B, hB⟩ := exists_sl2Act_infty (h (sl2Act A ∞))
    obtain ⟨k, hk⟩ := hh A B hB
    obtain ⟨k', hk'⟩ := hg B C (by rw [hB]; exact hC)
    refine ⟨k + k', ?_⟩
    filter_upwards [hk, (tendsto_atTop_add_const_right _ k tendsto_id).eventually hk']
      with n h1 h2
    dsimp only [id] at h2
    rw [Equiv.Perm.mul_apply, h1, h2, add_assoc]
  inv_mem' {g} hg A B h := by
    obtain ⟨k, hk⟩ := hg B A (by rw [h]; simp)
    refine ⟨-k, ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right _ (-k) tendsto_id).eventually hk] with n hn
    dsimp only [id] at hn
    rw [neg_add_cancel_right] at hn
    rw [Equiv.Perm.inv_eq_iff_eq, hn]

/-- Every generator of `thompsonT` is modular far along every Farey ray. -/
theorem thompsonT_le_modularAtTop : thompsonT ≤ modularAtTop := by
  unfold thompsonT
  rw [Subgroup.closure_le]
  rintro g ⟨S, h₁, h₂⟩ A B hB
  by_cases hc : A 1 0 = 0
  ·
    have hA : sl2Act A ∞ = sl2Act 1 ∞ := by rw [sl2Act_infty]; simp [hc]
    obtain ⟨j, hj⟩ := sl2Act_natCast_of_infty hA
    set R : ℚ := 1 + ∑ s ∈ S, |s|
    have hS : ∀ s ∈ S, -R ≤ s ∧ s ≤ R := fun s hs => by
      have := Finset.single_le_sum (f := fun s : ℚ => |s|) (fun _ _ => abs_nonneg _) hs
      constructor <;> [linarith [neg_abs_le s]; linarith [le_abs_self s]]
    obtain ⟨M, hMi, hM⟩ := h₂ (-R) R hS
    have hMA : sl2Act (M * A) ∞ = sl2Act B ∞ := by
      rw [hB, sl2Act_mul, Equiv.Perm.mul_apply, hA]; simpa using hMi.symm
    obtain ⟨k, hk⟩ := sl2Act_natCast_of_infty hMA
    obtain ⟨N, hN⟩ := exists_int_gt (R - j)
    refine ⟨k, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : ∀ y, sl2Act 1 y = y := fun y => by simp
    rw [← hk n, sl2Act_mul, Equiv.Perm.mul_apply, hj n, h1]
    refine hM _ (.inr ?_)
    have : (N : ℚ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  ·
    set x : ℚ := (A 0 0 : ℚ) / A 1 0
    have hc' : (A 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
    have hAx : sl2Act A ∞ = (x : OnePoint ℚ) := by rw [sl2Act_infty, if_neg hc']
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ s ∈ S, s ≤ x - δ ∨ x ≤ s := by
      obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ s ∈ S, s < x → δ ≤ x - s := by
        rcases (S.filter (· < x)).eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun s hs hsx => ?_⟩
          have : s ∈ S.filter (· < x) := Finset.mem_filter.2 ⟨hs, hsx⟩
          simp [he] at this
        · obtain ⟨s₀, hs₀, hmin⟩ := (S.filter (· < x)).exists_min_image (fun s => x - s) hne
          refine ⟨x - s₀, by linarith [(Finset.mem_filter.1 hs₀).2], fun s hs hsx => ?_⟩
          exact hmin s (Finset.mem_filter.2 ⟨hs, hsx⟩)
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rcases lt_or_ge s x with hsx | hsx
      · exact .inl (by linarith [hδS s hs hsx])
      · exact .inr hsx
    obtain ⟨M, hM⟩ := h₁ (x - δ) x hδS
    have hMx : g x = sl2Act M x := hM x (by linarith) le_rfl
    have hMA : sl2Act (M * A) ∞ = sl2Act B ∞ := by
      rw [hB, sl2Act_mul, Equiv.Perm.mul_apply, hAx, hMx]
    obtain ⟨k, hk⟩ := sl2Act_natCast_of_infty hMA
    set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
    have hdet : a * d - b * c = 1 := by have := A.det_coe; rwa [det_fin_two] at this
    obtain ⟨N, hN⟩ := exists_int_gt (δ⁻¹ + |c * d|)
    refine ⟨k, ?_⟩
    filter_upwards [eventually_ge_atTop (max N 0)] with n hn
    have hnN : (N : ℚ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have hn0 : (0 : ℚ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have hc2 : (1 : ℚ) ≤ (c : ℚ) * c := by
      have : (1 : ℤ) ≤ c * c := by nlinarith [Int.one_le_abs hc, abs_mul_abs_self c]
      exact_mod_cast this
    have hcd : -|(c : ℚ) * d| ≤ (c : ℚ) * d := neg_abs_le _
    have hD : δ⁻¹ < (c : ℚ) * (c * n + d) := by
      have : (n : ℚ) ≤ c * c * n := le_mul_of_one_le_left hn0 hc2
      push_cast at hN
      nlinarith
    have hDpos : 0 < (c : ℚ) * (c * n + d) := (inv_pos.2 hδ).trans hD
    have hden : (c : ℚ) * n + d ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hDpos; exact lt_irrefl _ hDpos
    have hdiff : x - (a * n + b) / (c * n + d) = ((c : ℚ) * (c * n + d))⁻¹ := by
      have hdet' : (a : ℚ) * d - b * c = 1 := by exact_mod_cast hdet
      simp only [x, a, b, c, d] at hdet' hc' hden ⊢
      field_simp
      linear_combination hdet'
    have hsmall : ((c : ℚ) * (c * n + d))⁻¹ ≤ δ := by
      rw [inv_le_comm₀ hDpos hδ]; exact hD.le
    have hAn : sl2Act A ((n : ℚ) : OnePoint ℚ) =
        (((a * n + b) / (c * n + d) : ℚ) : OnePoint ℚ) := by
      rw [sl2Act_coe, if_neg hden]
    rw [← hk n, sl2Act_mul, Equiv.Perm.mul_apply, hAn]
    refine hM _ ?_ ?_
    · linarith [inv_pos.2 hDpos]
    · linarith [inv_pos.2 hDpos]

/-- `x ↦ 2x` is not in Thompson's group `T`: its pieces would be `PGL₂(ℚ)`, not `PSL₂(ℤ)`.
Catalogue: qt-con-thompson-group. -/
theorem doubling_not_mem_thompsonT :
    ¬ ∃ g ∈ thompsonT, ∀ t : ℚ, g (t : OnePoint ℚ) = ((2 * t : ℚ) : OnePoint ℚ) := by
  rintro ⟨g, hg, h2⟩
  have hinf : g ∞ = ∞ := by
    by_contra hne
    obtain ⟨r, hr⟩ := ne_infty_iff_exists.1 hne
    have : g ∞ = g ((r / 2 : ℚ) : OnePoint ℚ) := by rw [h2, ← hr]; congr 1; ring
    exact infty_ne_coe _ (g.injective this)
  obtain ⟨k, hk⟩ := thompsonT_le_modularAtTop hg 1 1 (by simp [hinf])
  obtain ⟨n, hn, hkn⟩ := (hk.and (eventually_gt_atTop k)).exists
  simp only [sl2Act_coe] at hn
  norm_num at hn
  rw [h2] at hn
  have h' := coe_injective hn
  have : (n : ℚ) = k := by linarith
  have : n = k := by exact_mod_cast this
  omega

end NonMember

end OnePoint

namespace Representation

/-- The character `u ↦ u` of `ℚˣ` on `ℚ`. -/
def scal : Representation ℚ ℚˣ ℚ := (Algebra.lmul ℚ ℚ).toMonoidHom.comp (Units.coeHom ℚ)

/-- The character `u ↦ u⁻¹` of `ℚˣ` on `ℚ`. -/
def scalInv : Representation ℚ ℚˣ ℚ := scal.comp invMonoidHom

/-- `1 ⊗ 1 ⊗ 1` is a Clebsch–Gordan tensor for `χ ⊗ χ⁻¹ ⊗ 1`.
Catalogue: qt-def-clebsch-gordan-coefficients. -/
theorem mem_clebschGordan_dual :
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ) ∈ clebschGordan scal scalInv 1 := by
  have hlem : ∀ a : ℚ, a ≠ 0 → a ⊗ₜ[ℚ] a⁻¹ = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := fun a ha =>
    calc a ⊗ₜ[ℚ] a⁻¹ = (a • (1 : ℚ)) ⊗ₜ[ℚ] a⁻¹ := by rw [smul_eq_mul, mul_one]
      _ = (1 : ℚ) ⊗ₜ[ℚ] (a • a⁻¹) := smul_tmul _ _ _
      _ = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by rw [smul_eq_mul, mul_inv_cancel₀ ha]
  rw [clebschGordan, mem_invariants]
  intro g
  simp [scal, scalInv, hlem _ g.ne_zero]

/-- `1 ⊗ 1 ⊗ 1` is not invariant for `1 ⊗ 1 ⊗ χ`: `V_K` carries its action.
Catalogue: qt-def-clebsch-gordan-coefficients. -/
theorem not_mem_clebschGordan :
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ) ∉ clebschGordan 1 1 scal := by
  intro h
  rw [clebschGordan, mem_invariants] at h
  have := congrArg (fun x => _root_.TensorProduct.rid ℚ ℚ (_root_.TensorProduct.rid ℚ (ℚ ⊗[ℚ] ℚ) x))
    (h (Units.mk0 2 two_ne_zero))
  simp [scal] at this

end Representation

namespace Complex

namespace BonahonWongConstants

open Real in
/-- Bonahon–Wong's constants at `ω = e^{2πi/16}`, `N = 2`: `q² = ω⁸ = −1` is a primitive
square root of unity (the weak hypothesis), while `q = ω⁴ = i` is not (`evenTwo_not_strong`). -/
def evenTwo : BonahonWongConstants where
  ω := Units.mk0 (exp (2 * π * I / 16)) (exp_ne_zero _)
  N := 2
  isPrimitiveRoot := by
    have h := (isPrimitiveRoot_exp 16 (by norm_num)).pow (a := 8) (b := 2) (by norm_num) rfl
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa using h

open Real in
/-- `ω⁴ = i` at `evenTwo`. -/
theorem evenTwo_ω_pow_four : ((evenTwo.ω ^ 4 : ℂˣ) : ℂ) = I := by
  simp only [evenTwo, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [← exp_nat_mul, show ((4 : ℕ) : ℂ) * (2 * π * I / 16) = π / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]

variable (c : BonahonWongConstants)

/-- `ι² ε = 1` for all constants, under the weak hypothesis alone: the source's `ι² = ε⁻¹`. With
`ε = A^N` it fails at `evenTwo` (`N = 2`), where `ι² ε = i`.
Catalogue: qt-not-constants-q-a. -/
theorem ι_sq_mul_ε : c.ι ^ 2 * c.ε = 1 := by
  simp only [ι, ε, A]; group

/-- The source's `ε = ±1` if `A^{2N} = 1`, in the form `ε² = 1`.
Catalogue: qt-not-constants-q-a. -/
theorem ε_sq_eq_one_of_A_pow (h : c.A ^ (2 * c.N) = 1) : c.ε ^ 2 = 1 := by
  rw [ε, ← pow_mul, show c.N ^ 2 * 2 = 2 * c.N * c.N by ring, pow_mul, h, one_pow]

/-- At `evenTwo` (`N = 2`), `ε = A⁴ = ω⁻⁸ = −1`; with `ε = A^N` it would be `ω⁻⁴ = −i`.
Catalogue: qt-not-constants-q-a. -/
theorem evenTwo_ε : (evenTwo.ε : ℂ) = -1 := by
  have hε : evenTwo.ε = (evenTwo.ω ^ 4)⁻¹ ^ 2 := by
    show (evenTwo.ω⁻¹ ^ 2) ^ (2 ^ 2) = _
    group
  rw [hε, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, evenTwo_ω_pow_four, inv_I, neg_sq,
    I_sq]

/-- At `evenTwo` (`N = 2`), `ι = ω⁴ = i`.
Catalogue: qt-not-constants-q-a. -/
theorem evenTwo_ι : (evenTwo.ι : ℂ) = I := by
  rw [show evenTwo.ι = evenTwo.ω ^ 4 from rfl, evenTwo_ω_pow_four]

/-- `evenTwo` lies outside the strong hypothesis: `q = i` is not a primitive square root of unity,
so the statements under that hypothesis do not cover it.
Catalogue: qt-not-constants-q-a. -/
theorem evenTwo_not_strong : ¬ IsPrimitiveRoot evenTwo.q 2 := by
  intro h
  have h1 : ((evenTwo.q ^ 2 : ℂˣ) : ℂ) = 1 := by rw [h.pow_eq_one, Units.val_one]
  rw [Units.val_pow_eq_pow_val, show (evenTwo.q : ℂ) = I from evenTwo_ω_pow_four, I_sq] at h1
  norm_num at h1

end BonahonWongConstants

end Complex
