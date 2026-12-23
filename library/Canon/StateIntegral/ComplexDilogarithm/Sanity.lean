import Canon.StateIntegral.ComplexDilogarithm
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.StateIntegral.PhiMeromorphic
import Canon.Lemmas.StateIntegral.InversionPlane
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests of the quantum dilogarithm for a complex parameter

The function is unchanged by `b ↦ -b` and for real `b ≠ 0` it is `Complex.faddeevPhi`; for `b` on
the unit circle it has modulus `1` on the real line, and the continuation satisfies its functional
equation at sample points.  For every parameter with non-zero real part it is unchanged by
`b ↦ b⁻¹`; for every one with positive real part it is the exponential of the integral on the
whole strip and satisfies both functional equations and the inversion relation there.
-/

namespace StateIntegral.ComplexDilogarithmSanity

open Complex MeasureTheory ComplexConjugate

/-- For real positive `b` this is the quantum dilogarithm of a real parameter. -/
theorem faddeevPhiC_ofReal {b : ℝ} (hb : 0 < b) (z : ℂ) : faddeevPhiC b z = faddeevPhi b z := by
  have hp : faddeevPeriod (b : ℂ) = ((phiStep b : ℝ) : ℂ) := by
    unfold faddeevPeriod
    rw [← ofReal_inv]
    simp only [ofReal_re, phiStep]
    split_ifs with h
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
  set c : ℝ := (b⁻¹ + b⁻¹⁻¹)⁻¹
  have hc0 : 0 < c := by positivity
  have hc : StateIntegral.IsPhiHeight b c := by
    have h : c * (b + b⁻¹) = 1 := by
      simp only [c, inv_inv, add_comm b⁻¹ b]
      exact inv_mul_cancel₀ (by positivity)
    have h1 : 0 < c * b := mul_pos hc0 hb
    have h2 : 0 < c * b⁻¹ := mul_pos hc0 (inv_pos.2 hb)
    refine ⟨hc0.ne', ?_, ?_⟩ <;> rw [abs_of_pos hc0]
    · nlinarith [Real.pi_gt_three]
    · rw [div_eq_mul_inv]; nlinarith [Real.pi_gt_three]
  have hl : ∀ u : ℂ, |u.im| < (b + b⁻¹) / 2 →
      exp (faddeevPhiLog b u) = exp (StateIntegral.phiLog b u) := fun u hu => by
    have h1 : exp (faddeevPhiLog b u) =
        exp (∫ t : ℝ, StateIntegral.phiKernel b u (t + c * I)) := by
      simp only [faddeevPhiLog, StateIntegral.phiKernel, ← ofReal_inv, ofReal_re, c]
    have h2 : exp (StateIntegral.phiLog b u) = faddeevPhi b u := by
      rw [StateIntegral.faddeevPhi_eq hb hu]
      simp only [StateIntegral.phiLog]
    rw [h1, h2, StateIntegral.faddeevPhi_eq_of_height hb hc hc0 hu]
  have hk := StateIntegral.abs_sub_floor_mul_lt hb z.im
  set n : ℕ := ⌊|z.im| / StateIntegral.phiStep b⌋₊ with hn
  rw [faddeevPhiC]
  simp only [ofReal_re, if_neg hb.le.not_gt, hp, ← hn, if_neg hb.not_ge]
  rcases le_or_gt 0 z.im with h | h
  · rw [abs_of_nonneg h] at hk
    rw [if_pos h, StateIntegral.faddeevPhi_eq_phiUpper hb hk, StateIntegral.phiUpper,
      hl _ (by simpa using hk)]
  · rw [abs_of_neg h, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at hk
    rw [if_neg h.not_ge, StateIntegral.faddeevPhi_eq_phiLower hb hk, StateIntegral.phiLower,
      hl _ (by simpa using hk)]

/-- Changing the sign of the parameter does not change the function. -/
theorem faddeevPhiC_neg (b z : ℂ) : faddeevPhiC (-b) z = faddeevPhiC b z := by
  rcases lt_trichotomy b.re 0 with h | h | h
  · simp [faddeevPhiC, h, h.le.not_gt]
  · simp [faddeevPhiC, h]
  · simp [faddeevPhiC, h, h.le.not_gt]

/-- For a real parameter other than `0` this is the quantum dilogarithm of a real parameter, which
takes the same values at `b` and `-b`. -/
theorem faddeevPhiC_ofReal_ne_zero {b : ℝ} (hb : b ≠ 0) (z : ℂ) :
    faddeevPhiC b z = faddeevPhi b z := by
  rcases lt_or_gt_of_ne hb with h | h
  · rw [← neg_neg (b : ℂ), faddeevPhiC_neg, ← ofReal_neg, faddeevPhiC_ofReal (neg_pos.2 h)]
    simp [faddeevPhi, abs_neg]
  · exact faddeevPhiC_ofReal h z

/-- For an imaginary parameter the value is the default `1`. -/
theorem faddeevPhiC_default {b : ℂ} (hb : b.re = 0) (z : ℂ) : faddeevPhiC b z = 1 := by
  simp [faddeevPhiC, hb]

/-- At `b = i` and at `b = 0` the value is the default. -/
theorem faddeevPhiC_I_zero (z : ℂ) : faddeevPhiC I z = 1 ∧ faddeevPhiC 0 z = 1 :=
  ⟨faddeevPhiC_default (by simp) z, faddeevPhiC_default (by simp) z⟩

/-- For `b = 1` the value at the first zero `-i` is `0`, and so is the default at the pole `i`. -/
theorem faddeevPhiC_one_I : faddeevPhiC 1 (-I) = 0 ∧ faddeevPhiC 1 I = 0 := by
  have h1 : exp (2 * (Real.pi : ℂ) * (-I + 2⁻¹ * I)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * (-I + 2⁻¹ * I) = -(Real.pi * I) by ring, exp_neg, exp_pi_mul_I]
    norm_num
  have h2 : exp (2 * (Real.pi : ℂ) * (I - 2⁻¹ * I)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * (I - 2⁻¹ * I) = Real.pi * I by ring, exp_pi_mul_I]
  constructor
  · norm_num [faddeevPhiC, faddeevPeriod]
    simp [h1]
  · norm_num [faddeevPhiC, faddeevPeriod]
    simp [h2]

/-- A square root of `i` with positive real part, a parameter with `ℏ = 1/2`. -/
noncomputable def rootI : ℂ := ((√2 / 2 : ℝ) : ℂ) * (1 + I)

/-- Its square is `i`, its inverse is its conjugate and its `ℏ` is `1/2`. -/
theorem rootI_spec : rootI ^ 2 = I ∧ rootI⁻¹ = conj rootI ∧ 0 < rootI.re ∧
    ((rootI + rootI⁻¹) ^ 2)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : rootI ^ 2 = I := by
    simp only [rootI, ofReal_div, ofReal_ofNat]
    linear_combination ((1 + I) ^ 2 / 4) * h2 + I_sq / 2
  have hc : rootI * conj rootI = 1 := by
    simp only [rootI, map_mul, conj_ofReal, map_add, map_one, conj_I]
    push_cast
    linear_combination ((1 + I) * (1 - I) / 4) * h2 - I_sq / 2
  have hinv : rootI⁻¹ = conj rootI := inv_eq_of_mul_eq_one_right hc
  refine ⟨hsq, hinv, by simp [rootI], ?_⟩
  rw [hinv, show (rootI + conj rootI) ^ 2 = 2 by
    simp only [rootI, map_mul, conj_ofReal, map_add, map_one, conj_I]
    push_cast
    linear_combination h2]
  norm_num

/-- The functional equation carries the origin to `ib` above and to `-ib` below the strip of a
parameter on the unit circle. -/
theorem faddeevPhiC_rootI_shift :
    faddeevPhiC rootI (I * rootI) * (1 + exp (-(Real.pi : ℂ))) = faddeevPhiC rootI 0 ∧
      faddeevPhiC rootI (-(I * rootI)) = faddeevPhiC rootI 0 * (1 + exp (Real.pi : ℂ)) := by
  obtain ⟨hsq, hinv, hpos, -⟩ := rootI_spec
  have hre : rootI⁻¹.re = rootI.re := by rw [hinv, conj_re]
  have hp : faddeevPeriod rootI = rootI := if_pos hre.ge
  have hne : (1 : ℂ) + exp (-(Real.pi : ℂ)) ≠ 0 := by
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.2 (by positivity)
  have e1 : 2 * (Real.pi : ℂ) * rootI * (I * rootI - ((0 : ℕ) + 1 / 2) * rootI * I) =
      -(Real.pi : ℂ) := by
    linear_combination Real.pi * I * hsq + Real.pi * I_sq
  have e2 : 2 * (Real.pi : ℂ) * rootI * (-(I * rootI) + ((0 : ℕ) + 1 / 2) * rootI * I) =
      (Real.pi : ℂ) := by
    linear_combination -(Real.pi * I * hsq + Real.pi * I_sq)
  have h0 : faddeevPhiC rootI 0 = exp (faddeevPhiLog rootI 0) := by
    simp [faddeevPhiC, hpos.not_ge, hpos.le.not_gt]
  have him : (I * rootI).im = rootI.re := by simp
  have hi : |(I * rootI).im| = rootI.re := by rw [him, abs_of_pos hpos]
  refine ⟨?_, ?_⟩
  · rw [h0, faddeevPhiC]
    simp only [if_neg hpos.le.not_gt]
    rw [if_neg hpos.not_ge, if_pos (him.symm ▸ hpos.le), hp, hi,
      div_self hpos.ne', Nat.floor_one, Finset.prod_range_one, e1, div_mul_cancel₀ _ hne,
      Nat.cast_one, one_mul, show I * rootI - rootI * I = 0 by ring]
  · rw [h0, faddeevPhiC]
    simp only [if_neg hpos.le.not_gt]
    rw [if_neg hpos.not_ge, if_neg (by rw [neg_im, him]; linarith), hp, neg_im,
      abs_neg, hi, div_self hpos.ne', Nat.floor_one, Finset.prod_range_one, e2, Nat.cast_one,
      one_mul, show -(I * rootI) + rootI * I = 0 by ring]

/-- For `b = 2` the edges of the strip carry the first zero and the first pole. -/
theorem faddeevPhiC_two_edge :
    faddeevPhiC 2 (-((5 / 4 : ℝ) : ℂ) * I) = 0 ∧ faddeevPhiC 2 (((5 / 4 : ℝ) : ℂ) * I) = 0 := by
  have hf : (⌊(5 / 2 : ℝ)⌋₊) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hp : faddeevPeriod 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num [faddeevPeriod]
  have key : ∀ w : ℂ, (1 : ℂ) + exp w = 0 ↔ exp w = -1 := fun w => by
    constructor <;> intro h <;> linear_combination h
  constructor
  · rw [faddeevPhiC]
    simp only [re_ofNat, show ¬(2 : ℝ) < 0 by norm_num, if_false, hp, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num [hf, Finset.prod_range_succ]
    refine Or.inl ((key _).2 ?_)
    rw [show (-1 : ℂ) = exp (-(Real.pi * I)) by rw [exp_neg, exp_pi_mul_I]; norm_num]
    ring_nf
  · rw [faddeevPhiC]
    simp only [re_ofNat, show ¬(2 : ℝ) < 0 by norm_num, if_false, hp, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num [hf, Finset.prod_range_succ]
    refine Or.inl ((key _).2 ?_)
    rw [← exp_pi_mul_I]
    ring_nf

/-- For `b = 1` the point `2i` beyond the strip is a pole, where the value is `0`. -/
theorem faddeevPhiC_one_two_I : faddeevPhiC 1 (2 * I) = 0 := by
  rw [← ofReal_one, faddeevPhiC]
  norm_num [faddeevPeriod, Finset.prod_range_succ]
  refine Or.inr ?_
  rw [show 2 * (Real.pi : ℂ) * (2 * I - 3 / 2 * I) = Real.pi * I by ring, exp_pi_mul_I]
  norm_num

/-- On the whole strip of a parameter on the unit circle the function is the exponential of the
integral. -/
theorem faddeevPhiC_strip {b : ℂ} (hb : b⁻¹ = conj b) (hpos : 0 < b.re) {z : ℂ}
    (hz : |z.im| < (b.re + b⁻¹.re) / 2) : faddeevPhiC b z = exp (faddeevPhiLog b z) := by
  have hre : b⁻¹.re = b.re := by rw [hb, conj_re]
  have hn : ⌊|z.im| / (faddeevPeriod b).re⌋₊ = 0 := by
    rw [faddeevPeriod, if_pos hre.ge, Nat.floor_eq_zero, div_lt_one hpos]
    rw [hre] at hz; linarith
  simp [faddeevPhiC, hn, hpos.not_ge, hpos.le.not_gt]

/-- For a parameter on the unit circle `Φ_b` has modulus `1` on the real line. -/
theorem norm_faddeevPhiC_ofReal {b : ℂ} (hb : b⁻¹ = conj b) (hpos : 0 < b.re) (x : ℝ) :
    ‖faddeevPhiC b x‖ = 1 := by
  rw [faddeevPhiC_strip hb hpos (by rw [ofReal_im, abs_zero, hb, conj_re]; linarith),
    norm_exp, Real.exp_eq_one_iff]
  have h : conj (faddeevPhiLog b x) = -faddeevPhiLog b x := by
    simp only [faddeevPhiLog]
    rw [← integral_conj, ← integral_neg]
    refine Eq.trans ?_ (integral_neg_eq_self _ volume)
    refine integral_congr_ae (.of_forall fun t => ?_)
    set c : ℝ := (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹
    have hb' : conj (b⁻¹) = b := by rw [hb, conj_conj]
    simp only [map_div₀, map_mul, ← exp_conj, ← sinh_conj, map_add, conj_I, conj_ofReal,
      map_neg, map_ofNat, ofReal_neg, ← neg_div, div_eq_mul_inv _ b, map_mul, hb', ← hb]
    rw [show (-(t : ℂ)) + c * I = -((t : ℂ) + c * -I) by ring]
    simp only [mul_neg, neg_mul, sinh_neg, neg_neg, div_neg, neg_div]
    rw [mul_comm ((t : ℂ) + _) b, mul_comm b⁻¹ ((t : ℂ) + _)]
    ring_nf
  have := congrArg Complex.re h
  rw [conj_re, neg_re] at this
  linarith

/-- At `b = 1` the value at the origin is `exp (πi/12)`, so it is not `1`. -/
theorem faddeevPhiC_one_zero : faddeevPhiC 1 0 = exp (((Real.pi / 12 : ℝ) : ℂ) * I) := by
  rw [← ofReal_one, faddeevPhiC_ofReal one_pos, StateIntegral.faddeevPhi_zero one_pos]
  push_cast
  ring_nf

/-- For every parameter with non-zero real part inverting it changes no value in the plane. -/
theorem faddeevPhiC_inv_parameter {b : ℂ} (hb : b.re ≠ 0) (z : ℂ) :
    faddeevPhiC b⁻¹ z = faddeevPhiC b z := by
  rcases lt_or_gt_of_ne hb with h | h
  · have e := AndersenKashaev.faddeevPhiC_inv_of_re_pos (b := -b) (by simpa using neg_pos.2 h) z
    rwa [inv_neg, faddeevPhiC_neg, faddeevPhiC_neg] at e
  · exact AndersenKashaev.faddeevPhiC_inv_of_re_pos h z

/-- For every parameter with positive real part the function is the exponential of the integral on
the whole strip of width `re (b + b⁻¹)`, beyond the band of the smaller period. -/
theorem faddeevPhiC_strip_general {b : ℂ} (hb : 0 < b.re) {z : ℂ}
    (hz : |z.im| < (b + b⁻¹).re / 2) : faddeevPhiC b z = exp (faddeevPhiLog b z) :=
  AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog hb (by rwa [AndersenKashaev.width, ← add_re])

/-- Both functional equations, that of `b` and that of `b⁻¹`, hold whenever the two points lie in
the strip. -/
theorem faddeevPhiC_functional_equations {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    (|z.im| < b⁻¹.re / 2 → faddeevPhiC b (z - b / 2 * I) =
      (1 + exp (2 * Real.pi * b * z)) * faddeevPhiC b (z + b / 2 * I)) ∧
    (|z.im| < b.re / 2 → faddeevPhiC b (z - b⁻¹ / 2 * I) =
      (1 + exp (2 * Real.pi * b⁻¹ * z)) * faddeevPhiC b (z + b⁻¹ / 2 * I)) :=
  AndersenKashaev.faddeevPhiC_sub_half hb

/-- The inversion relation `Φ(x) Φ(-x) = exp (iπ x²) / ζ`, with `ζ = exp (iπ (1 + 2 c²) / 6)` and
`c = i (b + b⁻¹) / 2`. -/
theorem faddeevPhiC_inversion {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    faddeevPhiC b x * faddeevPhiC b (-x : ℂ) = exp (I * Real.pi * (x : ℂ) ^ 2) /
      exp (I * Real.pi * (1 + 2 * (I * (b + b⁻¹) / 2) ^ 2) / 6) := by
  have h0 : b ≠ 0 := fun h => by simp [h] at hb
  have hc : 1 + 2 * (I * (b + b⁻¹) / 2) ^ 2 = -(b ^ 2 + (b ^ 2)⁻¹) / 2 := by
    rw [mul_comm, ← inv_pow]
    linear_combination ((b + b⁻¹) ^ 2 / 2) * I_sq - mul_inv_cancel₀ h0
  rw [AndersenKashaev.faddeevPhiC_mul_neg hb, hc, ← exp_sub, ← exp_add]
  congr 1
  ring

/-- For a parameter off the circle and off the line, `b = 2 + i`, the square of the value at the
origin is `exp (πi (b² + b⁻²) / 12)`, which is not of modulus `1`. -/
theorem faddeevPhiC_generic_zero :
    faddeevPhiC (2 + I) 0 ^ 2 =
      exp (Real.pi * I * ((2 + I) ^ 2 + ((2 + I) ^ 2)⁻¹) / 12) := by
  have h := AndersenKashaev.faddeevPhiC_mul_neg (b := 2 + I) (by simp) 0
  simp only [ofReal_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, exp_zero, mul_one] at h
  rw [sq, h]

end StateIntegral.ComplexDilogarithmSanity
