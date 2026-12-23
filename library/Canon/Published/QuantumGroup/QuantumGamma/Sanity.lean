/-
Tests for the quantum gamma function at a root of unity.
-/
import Canon.Lemmas.StateIntegral.BetaKappa
import Canon.Lemmas.StateIntegral.InversionPlane
import Canon.Lemmas.StateIntegral.PhiMeromorphic
import Canon.Lemmas.StateIntegral.PhiProduct
import Canon.Published.QuantumGroup.QuantumGamma
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary

/-!
# Tests for the quantum gamma function at a root of unity

The function has the value `1` at `1`. It is multiplied by the quantum number `[z]` when `z` grows
by `1`, and by a multiple of `sin (πz)` when `z` grows by `r`. Its values at the positive integers
up to `r` are the quantum factorials. It is positive between `0` and `r + 1` and has a reflection
formula. The tests use the double sine function, for which they establish the same properties first.
-/

namespace Published.QuantumGroup.QuantumGammaSanity

open Complex StateIntegral Filter
open scoped Topology

variable {r : ℝ} {z : ℂ}

/-- The double sine function with the periods `1` and `r`. -/
noncomputable def doubleSine (r : ℝ) (z : ℂ) : ℂ :=
  exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)) * faddeevPhi (√r)⁻¹ 0 /
    faddeevPhi (√r)⁻¹ (I * (z - (r + 1) / 2) / √r)

/-- The quantum gamma function in terms of the double sine function. -/
theorem quantumGamma_eq (r : ℝ) (z : ℂ) :
    quantumGamma r z = √r * (2 * Real.sin (Real.pi / r)) ^ (1 - z) * doubleSine r z := by
  simp only [quantumGamma, doubleSine]
  ring

/-- The square of the complex number `√r`. -/
theorem sq_ofReal_sqrt (hr : 1 < r) : ((√r : ℝ) : ℂ) ^ 2 = r := by
  rw [← ofReal_pow, Real.sq_sqrt (by linarith)]

/-- The smaller period of the quantum dilogarithm of parameter `1 / √r` is `1 / √r`. -/
theorem phiStep_eq (hr : 1 < r) : phiStep (√r)⁻¹ = (√r)⁻¹ := by
  have h1 : 1 ≤ √r := Real.one_le_sqrt.2 hr.le
  rw [phiStep, inv_inv, min_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)]

/-- The factor in the functional equations of the quantum dilogarithm as a sine. -/
theorem one_add_exp_eq (x : ℂ) : 1 + exp (2 * Real.pi * I * (x - 1 / 2)) =
    2 * sin (Real.pi * x) * exp (Real.pi * I * (x - 1 / 2)) := by
  have h3 : 2 * Real.pi * I * (x - 1 / 2) =
      Real.pi * x * I + Real.pi * x * I - Real.pi * I := by ring
  have h4 : Real.pi * I * (x - 1 / 2) = Real.pi * x * I - Real.pi / 2 * I := by ring
  rw [h3, h4, exp_sub, exp_pi_mul_I, exp_add, exp_sub, exp_pi_div_two_mul_I, sin, neg_mul, exp_neg]
  have h5 := exp_ne_zero (Real.pi * x * I)
  field_simp
  ring_nf

/-- A functional equation of the quantum dilogarithm gives one of the double sine function. -/
theorem doubleSine_add {a : ℝ} {x : ℂ}
    (h : faddeevPhi (√r)⁻¹ (I * (z - (r + 1) / 2) / √r) =
      (1 + exp (2 * Real.pi * I * (x - 1 / 2))) *
        faddeevPhi (√r)⁻¹ (I * (z + a - (r + 1) / 2) / √r))
    (hx : exp (-Real.pi * I * (z + a - (r + 1) / 2) ^ 2 / (2 * r)) *
      exp (Real.pi * I * (x - 1 / 2)) = exp (-Real.pi * I * (z - (r + 1) / 2) ^ 2 / (2 * r)))
    (hs : sin (Real.pi * x) ≠ 0) :
    doubleSine r (z + a) = 2 * sin (Real.pi * x) * doubleSine r z := by
  rw [doubleSine, doubleSine, h, one_add_exp_eq, ← hx]
  have h4 := exp_ne_zero (Real.pi * I * (x - 1 / 2))
  generalize exp (Real.pi * I * (x - 1 / 2)) = E at *
  generalize faddeevPhi (√r)⁻¹ (I * (z + a - (r + 1) / 2) / √r) = F at *
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · field_simp

/-- The period `1` of the double sine function. -/
theorem doubleSine_add_one (hr : 1 < r) (hz : sin (Real.pi * (z / r)) ≠ 0) :
    doubleSine r (z + 1) = 2 * sin (Real.pi * (z / r)) * doubleSine r z := by
  have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h6 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (inv_pos.1 hb).ne'
  have h1 : 2 * Real.pi * ((√r)⁻¹ : ℝ) * (I * (z - r / 2) / √r) =
      2 * Real.pi * I * (z / r - 1 / 2) := by
    push_cast
    rw [← sq_ofReal_sqrt hr]
    field_simp
  have h2 := faddeevPhi_sub_half hb (z := I * (z - r / 2) / √r) (by
    rw [phiStep_eq hr, h1, one_add_exp_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz) (exp_ne_zero _))
  rw [phiStep_eq hr, h1, ofReal_inv,
    show I * (z - r / 2) / √r - (√r : ℂ)⁻¹ / 2 * I = I * (z - (r + 1) / 2) / √r by ring,
    show I * (z - r / 2) / √r + (√r : ℂ)⁻¹ / 2 * I =
      I * (z + (1 : ℝ) - (r + 1) / 2) / √r by rw [ofReal_one]; ring] at h2
  rw [← ofReal_one]
  refine doubleSine_add h2 ?_ hz
  rw [← exp_add]
  congr 1
  rw [ofReal_one]
  field_simp
  ring

/-- The half-width of the strip of the quantum dilogarithm of parameter `1 / √r`. -/
theorem halfWidth_eq (hr : 1 < r) : phiHalfWidth (√r)⁻¹ = (r + 1) / 2 / √r := by
  have h : 0 < √r := Real.sqrt_pos.2 (by linarith)
  rw [phiHalfWidth, inv_inv]
  field_simp
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- The strip `0 < Re z < r + 1` corresponds to the strip of the quantum dilogarithm. -/
theorem abs_im_lt (hr : 1 < r) (h0 : 0 < z.re) (h1 : z.re < r + 1) :
    |(I * (z - (r + 1) / 2) / √r).im| < phiHalfWidth (√r)⁻¹ := by
  have h : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have h2 : (I * (z - (r + 1) / 2) / √r).im = (z.re - (r + 1) / 2) / √r := by
    rw [div_ofReal_im, I_mul_im, sub_re, div_ofNat_re, add_re, ofReal_re, one_re]
  rw [h2, halfWidth_eq hr, abs_div, abs_of_pos h, div_lt_div_iff_of_pos_right h, abs_lt]
  constructor <;> linarith

/-- The period `r` of the double sine function. -/
theorem doubleSine_add_self (hr : 1 < r) (h0 : 0 < z.re) (h1 : z.re < 1) :
    doubleSine r (z + r) = 2 * sin (Real.pi * z) * doubleSine r z := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hs : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have h6 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h2 : 2 * Real.pi * √r * (I * (z - 1 / 2) / √r) = 2 * Real.pi * I * (z - 1 / 2) := by
    field_simp
  have h3 := faddeevPhi_sub_half_mul hs (z := I * (z - 1 / 2) / √r) (by
    rw [div_ofReal_im, I_mul_im, sub_re, div_ofNat_re, one_re, abs_div, abs_of_pos hs,
      inv_eq_one_div, div_right_comm, div_lt_div_iff_of_pos_right hs, abs_lt]
    constructor <;> linarith)
  rw [h2, show I * (z - 1 / 2) / √r - √r / 2 * I = I * (z - (r + 1) / 2) / √r by
      rw [← sq_ofReal_sqrt hr]
      field_simp
      ring,
    show I * (z - 1 / 2) / √r + √r / 2 * I = I * (z + r - (r + 1) / 2) / √r by
      rw [← sq_ofReal_sqrt hr]
      field_simp
      ring] at h3
  have h4 (x : ℂ) (h : |x.im| < phiHalfWidth (√r)⁻¹) : faddeevPhi √r x = faddeevPhi (√r)⁻¹ x := by
    simpa only [inv_inv] using faddeevPhi_inv_strip (inv_pos.2 hs) h
  rw [h4 _ (abs_im_lt hr h0 (by linarith)),
    h4 _ (abs_im_lt hr (by simp; linarith) (by simp; linarith))] at h3
  refine doubleSine_add h3 ?_ fun h => ?_
  · rw [← exp_add]
    congr 1
    field_simp
    ring
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h
    rw [mul_comm] at hk
    have h7 := congrArg re (mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) hk)
    rw [intCast_re] at h7
    rw [h7] at h0 h1
    norm_cast at h0 h1
    omega

/-- The double sine function is continuous in the strip `0 < Re z < r + 1`. -/
theorem continuousAt_doubleSine (hr : 1 < r) (h0 : 0 < z.re) (h1 : z.re < r + 1) :
    ContinuousAt (doubleSine r) z := by
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h2 := abs_im_lt hr h0 h1
  refine ContinuousAt.div (by fun_prop) ?_ (faddeevPhi_ne_zero' hb h2)
  exact (differentiableAt_faddeevPhi' hb h2).continuousAt.comp
    (f := fun z : ℂ => I * (z - (r + 1) / 2) / √r) (by fun_prop)

/-- The double sine function is positive between `0` and `r + 1`. -/
theorem exists_doubleSine_eq (hr : 1 < r) {x : ℝ} (h0 : 0 < x) (h1 : x < r + 1) :
    ∃ s : ℝ, 0 < s ∧ doubleSine r x = s := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h2 := abs_im_lt (z := x) hr h0 h1
  have h3 : I * (x - (r + 1) / 2) / √r = (((x - (r + 1) / 2) / √r : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h3, im_ofReal_mul, I_im, mul_one] at h2
  obtain ⟨s, hs, h4⟩ := exists_faddeevPhi_mul_I hb h2
  refine ⟨s⁻¹, inv_pos.2 hs, ?_⟩
  have h6 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (inv_pos.1 hb).ne'
  rw [doubleSine, h3, h4, faddeevPhi_zero hb, mul_comm (s : ℂ), ← div_div, ← exp_add, ← exp_sub]
  rw [show _ - _ = (0 : ℂ) from ?_, exp_zero, one_div, ofReal_inv]
  push_cast
  rw [← sq_ofReal_sqrt hr]
  field_simp
  ring

/-- The reflection formula of the double sine function, where neither factor is `0`. -/
theorem doubleSine_mul_doubleSine (hr : 1 < r)
    (h : doubleSine r z * doubleSine r (r + 1 - z) ≠ 0) :
    doubleSine r z * doubleSine r (r + 1 - z) = 1 := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hb : 0 < (√r)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h1 : I * (r + 1 - z - (r + 1) / 2) / √r = -(I * (z - (r + 1) / 2) / √r) := by ring
  have h2 : (r + 1 - z - (r + 1) / 2) ^ 2 = (z - (r + 1) / 2) ^ 2 := by ring
  simp only [doubleSine, h1, h2] at h ⊢
  have h3 : faddeevPhi (√r)⁻¹ (I * (z - (r + 1) / 2) / √r) *
      faddeevPhi (√r)⁻¹ (-(I * (z - (r + 1) / 2) / √r)) ≠ 0 := fun h3 => h (by
    rw [div_mul_div_comm, h3, div_zero])
  have h4 := faddeevPhi_mul_neg_of_ne_zero hb h3
  rw [div_mul_div_comm, div_eq_one_iff_eq h3, h4, mul_mul_mul_comm, ← sq (faddeevPhi _ _),
    mul_comm, ← exp_add]
  congr 2
  rw [div_pow, mul_pow, I_sq, sq_ofReal_sqrt hr]
  field_simp
  ring

/-- The double sine function has the value `1 / √r` at `1`. -/
theorem doubleSine_one (hr : 1 < r) : doubleSine r 1 = (√r)⁻¹ := by
  have hr0 : r ≠ 0 := by linarith
  -- the values at `1` and at `r`
  obtain ⟨s, hs, h1⟩ := exists_doubleSine_eq (x := 1) hr one_pos (by linarith)
  obtain ⟨t, ht, h2⟩ := exists_doubleSine_eq (x := r) hr (by linarith) (by linarith)
  rw [ofReal_one] at h1
  have h3 : s * t = 1 := by
    have h4 := doubleSine_mul_doubleSine (z := 1) hr (by
      rw [add_sub_cancel_right, h1, h2, ← ofReal_mul]
      exact ofReal_ne_zero.2 (mul_pos hs ht).ne')
    rw [add_sub_cancel_right, h1, h2] at h4
    exact_mod_cast h4
  have h5 : t = r * s := by
    have hlim (c : ℝ) : Tendsto (fun ε : ℝ => ε⁻¹ * sin (Real.pi * (ε / c))) (𝓝[>] 0)
        (𝓝 ((Real.pi / c : ℝ) : ℂ)) := by
      have h : HasDerivAt (fun ε : ℝ => Real.sin (Real.pi * (ε / c))) (Real.pi / c) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).div_const c).const_mul Real.pi
        simpa [div_eq_mul_inv] using this.sin
      have h' := (continuous_ofReal.tendsto _).comp h.tendsto_slope_zero_right
      refine h'.congr fun ε => ?_
      simp
    have hcont (x : ℝ) (hx : 0 < x) (hx' : x < r + 1) :
        Tendsto (fun ε : ℝ => doubleSine r (ε + x)) (𝓝[>] 0) (𝓝 (doubleSine r x)) := by
      have h : ContinuousAt (fun ε : ℝ => doubleSine r (ε + x)) 0 :=
        (continuousAt_doubleSine (z := ((0 : ℝ) : ℂ) + x) hr (by simpa) (by simpa)).comp
          (f := fun ε : ℝ => (ε : ℂ) + x) (by fun_prop)
      simpa [ContinuousAt] using h.tendsto.mono_left nhdsWithin_le_nhds
    have h6 := (hcont r (by linarith) (by linarith)).mul (hlim r)
    have h7 := (hcont 1 one_pos (by linarith)).mul (hlim 1)
    have h8 := tendsto_nhds_unique (h6.congr' ?_) h7
    · rw [h2, ofReal_one, h1] at h8
      have h9 : t * (Real.pi / r) = s * (Real.pi / 1) := by exact_mod_cast h8
      field_simp at h9
      linarith
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      rw [doubleSine_add_self hr (by simpa using hε.1) (by simpa using hε.2), ofReal_one,
        doubleSine_add_one hr ?_, div_one]
      · ring
      · have h10 : 0 < ε / r ∧ ε / r < 1 := by
          rw [div_lt_one (by linarith)]
          exact ⟨div_pos hε.1 (by linarith), hε.2.trans hr⟩
        rw [← ofReal_div, ← ofReal_mul, ← ofReal_sin]
        exact ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h10.1)
          (mul_lt_of_lt_one_right Real.pi_pos h10.2)).ne'
  rw [h5] at h3
  have h6 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  rw [h1, eq_inv_of_mul_eq_one_left (a := s) (b := √r) ?_, ofReal_inv]
  refine (sq_eq_sq₀ (mul_pos hs h6).le zero_le_one).1 ?_
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  linarith

/-- `Γ_r(1) = 1`. -/
theorem quantumGamma_one (hr : 1 < r) : quantumGamma r 1 = 1 := by
  rw [quantumGamma_eq, sub_self, cpow_zero, mul_one, doubleSine_one hr, ofReal_inv]
  exact mul_inv_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne')

/-- `Γ_2(1) = 1`. -/
theorem quantumGamma_two_one : quantumGamma 2 1 = 1 :=
  quantumGamma_one one_lt_two

/-- `Γ_2(3 / 2) = 1`. -/
theorem quantumGamma_two_three_halves : quantumGamma 2 (3 / 2) = 1 := by
  have h1 : (3 / 2 : ℂ) - ((2 : ℝ) + 1) / 2 = 0 := by norm_num
  have h2 : faddeevPhi (√2)⁻¹ 0 ≠ 0 := faddeevPhi_ne_zero' (by positivity) (by
    rw [zero_im, abs_zero]
    exact phiHalfWidth_pos (by positivity))
  have h3 : (1 - 3 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  have h4 : ((2 : ℂ) * (1 : ℝ)) = ((2 : ℝ) : ℂ) := by norm_num
  simp only [quantumGamma, h1, Real.sin_pi_div_two, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, exp_zero, mul_one]
  rw [mul_div_cancel_right₀ _ h2, h3, h4, ← ofReal_cpow two_pos.le, ← ofReal_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_add two_pos]
  norm_num

/-- The number `2 sin (π / r)` is not `0` for `r > 1`. -/
theorem two_mul_sin_ne_zero (hr : 1 < r) : (2 * Real.sin (Real.pi / r) : ℂ) ≠ 0 := by
  have h0 : 0 < Real.pi / r := div_pos Real.pi_pos (by linarith)
  refine mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi h0 ?_).ne')
  exact div_lt_self Real.pi_pos hr

/-- `Γ_r(z + 1) = [z] Γ_r(z)` when `[z]` is not `0`. -/
theorem quantumGamma_add_one (hr : 1 < r) (hz : sin (Real.pi * (z / r)) ≠ 0) :
    quantumGamma r (z + 1) =
      sin (Real.pi * (z / r)) / sin (Real.pi / r) * quantumGamma r z := by
  have h0 := two_mul_sin_ne_zero hr
  have h1 : (2 * Real.sin (Real.pi / r) : ℂ) ^ (1 - z) =
      (2 * Real.sin (Real.pi / r)) ^ (1 - (z + 1)) * (2 * Real.sin (Real.pi / r)) := by
    nth_rewrite 3 [← cpow_one (2 * Real.sin (Real.pi / r) : ℂ)]
    rw [← cpow_add _ _ h0, sub_add_eq_sub_sub, sub_add_cancel]
  rw [quantumGamma_eq, quantumGamma_eq, doubleSine_add_one hr hz, h1]
  push_cast at h0 ⊢
  have h2 := right_ne_zero_of_mul h0
  field_simp

/-- `Γ_2(1 / 2) = √2`, since `[1 / 2] = 1 / √2`. -/
theorem quantumGamma_two_one_half : quantumGamma 2 (1 / 2) = √2 := by
  have h1 : sin (Real.pi * ((1 / 2) / (2 : ℝ))) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [← Real.sin_pi_div_four]
    push_cast
    congr 1
    ring
  have h2 : (√2 / 2 : ℝ) ≠ 0 := by positivity
  have h3 := quantumGamma_add_one one_lt_two (h1 ▸ ofReal_ne_zero.2 h2)
  rw [show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num, quantumGamma_two_three_halves, h1, ofReal_ofNat,
    sin_pi_div_two, div_one] at h3
  rw [eq_inv_of_mul_eq_one_right h3.symm, ← ofReal_inv, inv_div, Real.div_sqrt]

/-- For a natural number `r` and `n < r` the value at `n + 1` is the quantum factorial `[n]!`. -/
theorem quantumGamma_natCast_add_one {r : ℕ} (hr : 1 < r) {n : ℕ} (hn : n < r) :
    quantumGamma r (n + 1) = _root_.QuantumGroup.sineFactorial r n := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  induction n with
  | zero => simpa [_root_.QuantumGroup.sineFactorial] using quantumGamma_one hr'
  | succ n ih =>
    have h1 : Real.sin (Real.pi * ((n + 1) / r)) ≠ 0 := by
      have h2 : 0 < ((n : ℝ) + 1) / r := by positivity
      refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h2)
        (mul_lt_of_lt_one_right Real.pi_pos ?_)).ne'
      rw [div_lt_one (by positivity)]
      exact_mod_cast hn
    have h3 := quantumGamma_add_one (z := n + 1) hr' (by exact_mod_cast ofReal_ne_zero.2 h1)
    rw [Nat.cast_succ, h3, ih (by omega), _root_.QuantumGroup.sineFactorial,
      _root_.QuantumGroup.sineFactorial, Finset.prod_range_succ]
    push_cast
    rw [mul_comm, mul_div_assoc (Real.pi : ℂ)]

/-- The reflection formula, where neither factor is `0`. -/
theorem quantumGamma_mul_quantumGamma (hr : 1 < r)
    (h : quantumGamma r z * quantumGamma r (r + 1 - z) ≠ 0) :
    quantumGamma r z * quantumGamma r (r + 1 - z) = r * (2 * sin (Real.pi / r)) ^ (1 - r : ℂ) := by
  have h0 := two_mul_sin_ne_zero hr
  have h1 : quantumGamma r z * quantumGamma r (r + 1 - z) =
      √r ^ 2 * ((2 * Real.sin (Real.pi / r)) ^ (1 - z) * (2 * Real.sin (Real.pi / r)) ^ (z - r)) *
        (doubleSine r z * doubleSine r (r + 1 - z)) := by
    rw [quantumGamma_eq, quantumGamma_eq, show 1 - (r + 1 - z) = z - (r : ℂ) by ring]
    ring
  rw [h1, doubleSine_mul_doubleSine hr (right_ne_zero_of_mul (h1 ▸ h)), ← cpow_add _ _ h0,
    sq_ofReal_sqrt hr, mul_one, ofReal_sin, ofReal_div]
  congr 2
  ring

/-- The quantum gamma function is positive between `0` and `r + 1`. -/
theorem exists_quantumGamma_eq (hr : 1 < r) {x : ℝ} (h0 : 0 < x) (h1 : x < r + 1) :
    ∃ y : ℝ, 0 < y ∧ quantumGamma r x = y := by
  obtain ⟨s, hs, h2⟩ := exists_doubleSine_eq hr h0 h1
  have h3 : 0 < 2 * Real.sin (Real.pi / r) := by
    refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ?_ (div_lt_self Real.pi_pos hr))
    exact div_pos Real.pi_pos (by linarith)
  refine ⟨√r * (2 * Real.sin (Real.pi / r)) ^ (1 - x) * s, by positivity, ?_⟩
  rw [quantumGamma_eq, h2]
  push_cast [ofReal_cpow h3.le]
  rfl

/-- The behaviour when `z` grows by `r`. -/
theorem quantumGamma_add_self (hr : 1 < r) (h0 : 0 < z.re) (h1 : z.re < 1) :
    quantumGamma r (z + r) =
      2 * sin (Real.pi * z) / (2 * sin (Real.pi / r)) ^ (r : ℂ) * quantumGamma r z := by
  have h2 := two_mul_sin_ne_zero hr
  rw [quantumGamma_eq, quantumGamma_eq, doubleSine_add_self hr h0 h1,
    show 1 - (z + r) = 1 - z - (r : ℂ) by ring, cpow_sub _ _ h2]
  push_cast
  ring

end Published.QuantumGroup.QuantumGammaSanity
