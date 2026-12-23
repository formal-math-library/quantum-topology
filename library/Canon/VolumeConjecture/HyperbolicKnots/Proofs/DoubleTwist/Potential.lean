import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.InnerRate
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The rate of the double twist knots

The invariants of a double twist knot are a sum over the colours of its two bands.  In the centred
variables `u`, `v` of the colours the part of the exponential rate that does not depend on the
twists is

`g (u + q) + g (u - q) + 2 π i q v`, where `g = TwistKnots.innerRate`,

at the critical point `q` of this function, which satisfies `sin (π q) = i tan (π v) cos (π u)`.  So
it is the sum of the rates of two ideal octahedra.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.shift`: the critical point `q`.
* `KashaevVolumeConjecture.DoubleTwist.domain`: the colours for which `u + q` and `u - q` lie over
  the open interval `(-1/2, 1/2)`.
* `KashaevVolumeConjecture.DoubleTwist.rate`: the rate.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.analyticAt_rate`
* `KashaevVolumeConjecture.DoubleTwist.hasFDerivAt_rate`: the derivative of the rate, and
  `KashaevVolumeConjecture.DoubleTwist.exp_slope`: its first component in closed form.
-/

noncomputable section

open Complex Set
open WRT.FigureEightAsymptotics (lobDeriv)
open scoped ComplexConjugate Real

namespace KashaevVolumeConjecture

namespace TwistKnots

variable {z : ℂ}

/-- The derivative of the inner rate. -/
def innerSlope (z : ℂ) : ℂ :=
  (lobDeriv (π / 4 + π * z / 2) - lobDeriv (π / 4 - π * z / 2)) / 2

/-- The inner rate is holomorphic over the open strip. -/
theorem hasDerivAt_innerRate (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt innerRate (innerSlope z) z := by
  have h := (hasDerivAt_potential (B := 0) hz).add ((hasDerivAt_id z).const_mul (2 * π * I))
  refine (h.congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_deriv ?_
  · simp [potential]
  · simp [potentialDeriv, innerSlope]

/-- The inner rate is analytic over the open strip. -/
theorem analyticAt_innerRate (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    AnalyticAt ℂ innerRate z := by
  have ho : IsOpen {w : ℂ | w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} := isOpen_Ioo.preimage continuous_re
  exact DifferentiableOn.analyticAt (fun w hw =>
    (hasDerivAt_innerRate hw).differentiableAt.differentiableWithinAt) (ho.mem_nhds hz)

/-- The derivative of the inner rate is a difference of logarithms. -/
theorem innerSlope_eq (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    innerSlope z = log (2 * sin (π / 4 - π * z / 2)) - log (2 * sin (π / 4 + π * z / 2)) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hz
  rw [innerSlope, WRT.FigureEightAsymptotics.lobDeriv_eq h1.1 (by linarith [h1.2]),
    WRT.FigureEightAsymptotics.lobDeriv_eq h2.1 (by linarith [h2.2])]
  ring

/-- The exponential of the derivative of the inner rate. -/
theorem exp_innerSlope_mul (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    1 + sin (π * z) ≠ 0 ∧ cexp (innerSlope z) * (1 + sin (π * z)) = cos (π * z) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hz
  have hs1 := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h1.1 (by linarith [h1.2])
  have hs2 := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h2.1 (by linarith [h2.2])
  have n1 : 2 * sin (π / 4 + π * z / 2) ≠ 0 := fun h => by simp [h] at hs1
  have n2 : 2 * sin (π / 4 - π * z / 2) ≠ 0 := fun h => by simp [h] at hs2
  have e1 : (π : ℂ) / 4 - π * z / 2 = π / 2 - (π / 4 + π * z / 2) := by ring
  have e2 : (π : ℂ) * z = 2 * (π / 4 + π * z / 2) - π / 2 := by ring
  rw [innerSlope_eq hz, exp_sub, exp_log n1, exp_log n2, e1, sin_pi_div_two_sub]
  rw [e2, sin_sub_pi_div_two, cos_sub_pi_div_two, ← e2, cos_two_mul, sin_two_mul]
  have h := sin_sq_add_cos_sq (π / 4 + π * z / 2)
  generalize sin (π / 4 + π * z / 2) = a at *
  generalize cos (π / 4 + π * z / 2) = b at *
  have h' : 1 + -(2 * b ^ 2 - 1) = 2 * a ^ 2 := by linear_combination (-2) * h
  have ha : a ≠ 0 := right_ne_zero_of_mul n1
  refine ⟨by rw [h']; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 ha), ?_⟩
  rw [h']
  field_simp

/-- The imaginary part of the derivative of the inner rate. -/
theorem abs_im_innerSlope_le (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    |(innerSlope z).im| ≤ π / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hz
  have a1 := WRT.FigureEightAsymptotics.abs_arg_sin_le ⟨h1.1.le, h1.2.le⟩
    ((π : ℂ) / 4 + π * z / 2).im
  have a2 := WRT.FigureEightAsymptotics.abs_arg_sin_le ⟨h2.1.le, h2.2.le⟩
    ((π : ℂ) / 4 - π * z / 2).im
  rw [re_add_im] at a1 a2
  have e1 := WRT.FigureEightAsymptotics.im_lobDeriv h1.1 (by linarith [h1.2])
  have e2 := WRT.FigureEightAsymptotics.im_lobDeriv h2.1 (by linarith [h2.2])
  rw [innerSlope, div_ofNat_im, sub_im, e1, e2]
  rw [re_angle_add] at a1
  rw [re_angle_sub] at a2
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The imaginary part of the derivative of the inner rate does not reach its bounds. -/
theorem abs_im_innerSlope_lt (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    |(innerSlope z).im| < π / 2 := by
  have hπ := Real.pi_pos
  refine (abs_im_innerSlope_le hz).lt_of_ne fun h0 => ?_
  have h1 : (cexp (innerSlope z)).re = 0 := by
    rw [exp_re, ← Real.cos_abs, h0, Real.cos_pi_div_two, mul_zero]
  obtain ⟨a, ha⟩ : ∃ a, a = π * z.re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = π * z.im := ⟨_, rfl⟩
  have hab : π * z = a + b * I := by
    apply Complex.ext <;> simp [ha, hb]
  have h3 := congrArg re (show cexp (innerSlope z) * normSq (1 + sin (π * z)) =
    cos (π * z) * conj (1 + sin (π * z)) by rw [← (exp_innerSlope_mul hz).2, mul_assoc, mul_conj])
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  rw [re_mul_ofReal, h1, zero_mul, hab, cos_add_mul_I, sin_add_mul_I, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_cosh, ← ofReal_sinh] at h3
  simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, sub_re, mul_re, add_re, ofReal_re,
    ofReal_im, I_re, I_im, one_re, neg_re, neg_im, mul_im, sub_im, add_im, one_im] at h3
  have h4 : 0 < Real.cosh b + Real.sin a := by
    nlinarith [Real.sin_sq_add_cos_sq a, Real.neg_one_le_sin a, Real.one_le_cosh b]
  refine (mul_pos hc h4).ne' ?_
  linear_combination -h3 - Real.cos a * Real.sin a * Real.cosh_sq b

end TwistKnots

namespace DoubleTwist

open TwistKnots

variable {z : ℂ} {p : ℂ × ℂ}

/-- The inverse hyperbolic sine. -/
def arsinh (z : ℂ) : ℂ := log (z + (1 + z ^ 2) ^ (1 / 2 : ℂ))

/-- The square of the square root. -/
theorem sqrt_one_add_sq (z : ℂ) : ((1 + z ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z ^ 2 := by
  rw [one_div, cpow_ofNat_inv_pow]

/-- The exponentials of the inverse hyperbolic sine. -/
theorem exp_arsinh (z : ℂ) : cexp (arsinh z) = z + (1 + z ^ 2) ^ (1 / 2 : ℂ) ∧
    cexp (-arsinh z) = (1 + z ^ 2) ^ (1 / 2 : ℂ) - z := by
  have h := sqrt_one_add_sq z
  have h0 : z + (1 + z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 => by
    have : (1 : ℂ) = 0 := by
      linear_combination ((1 + z ^ 2) ^ (1 / 2 : ℂ) - z) * h0 - h
    exact one_ne_zero this
  have h1 : cexp (arsinh z) = z + (1 + z ^ 2) ^ (1 / 2 : ℂ) := exp_log h0
  refine ⟨h1, ?_⟩
  rw [exp_neg, h1]
  field_simp
  linear_combination -h

/-- The inverse hyperbolic sine is a right inverse. -/
theorem sinh_arsinh (z : ℂ) : sinh (arsinh z) = z := by
  rw [sinh, (exp_arsinh z).1, (exp_arsinh z).2]
  ring

/-- The hyperbolic cosine of the inverse hyperbolic sine. -/
theorem cosh_arsinh (z : ℂ) : cosh (arsinh z) = (1 + z ^ 2) ^ (1 / 2 : ℂ) := by
  rw [cosh, (exp_arsinh z).1, (exp_arsinh z).2]
  ring

/-- Away from its cuts the inverse hyperbolic sine is analytic. -/
theorem analyticAt_arsinh (h : |(arsinh z).im| < π / 2) : AnalyticAt ℂ arsinh z := by
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.1 h)
  have h1 : 0 < (cexp (arsinh z)).re := by
    rw [exp_re]
    exact mul_pos (Real.exp_pos _) hc
  have h2 : 0 < (cexp (-arsinh z)).re := by
    rw [exp_re, neg_im, Real.cos_neg]
    exact mul_pos (Real.exp_pos _) hc
  have h3 : 0 < ((1 + z ^ 2) ^ (1 / 2 : ℂ)).re := by
    rw [← cosh_arsinh, cosh, div_ofNat_re, add_re]
    linarith
  have h4 : 1 + z ^ 2 ∈ slitPlane := by
    rw [← sqrt_one_add_sq, mem_slitPlane_iff]
    generalize (1 + z ^ 2) ^ (1 / 2 : ℂ) = w at h3
    by_cases hw : w.im = 0
    · left
      rw [sq, mul_re, hw]
      nlinarith
    · right
      rw [sq, mul_im]
      exact fun h => mul_ne_zero h3.ne' hw (by linarith)
  refine AnalyticAt.clog ?_ (mem_slitPlane_iff.2 (Or.inl (by rwa [← (exp_arsinh z).1])))
  exact analyticAt_id.add ((analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const h4)

/-- Half of the partial derivative of the rate in the second variable, with the sign changed. -/
def drop (p : ℂ × ℂ) : ℂ := arsinh (tan (π * p.2) * cos (π * p.1))

/-- The critical point of the rate of two octahedra. -/
def shift (p : ℂ × ℂ) : ℂ := I * drop p / π

/-- The colours for which the critical point lies in the domain of the rate. -/
def domain : Set (ℂ × ℂ) := {p | |p.2.re| < 1 / 2 ∧ |p.1.re| + |(shift p).re| < 1 / 2}

/-- The part of the rate of the invariants that all double twist knots have in common. -/
def rate (p : ℂ × ℂ) : ℂ :=
  innerRate (p.1 + shift p) + innerRate (p.1 - shift p) - 2 * drop p * p.2

/-- The partial derivative of the rate in the first variable. -/
def slope (p : ℂ × ℂ) : ℂ := innerSlope (p.1 + shift p) + innerSlope (p.1 - shift p)

/-- Both octahedra lie in the domain of their rate. -/
theorem re_add_shift_mem (hp : p ∈ domain) :
    (p.1 + shift p).re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      (p.1 - shift p).re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have h := hp.2
  have h1 := abs_le.1 (le_refl |p.1.re|)
  have h2 := abs_le.1 (le_refl |(shift p).re|)
  rw [add_re, sub_re]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The imaginary part of the derivative in the first variable. -/
theorem abs_im_slope_lt (hp : p ∈ domain) : |(slope p).im| < π := by
  obtain ⟨h1, h2⟩ := re_add_shift_mem hp
  rw [slope, add_im]
  linarith [abs_add_le (innerSlope (p.1 + shift p)).im (innerSlope (p.1 - shift p)).im,
    abs_im_innerSlope_lt h1, abs_im_innerSlope_lt h2]

/-- Over the open interval the cosine does not vanish. -/
theorem cos_ne_zero_of_abs_re_lt (hz : |z.re| < 1 / 2) : cos (π * z) ≠ 0 := by
  have hπ := Real.pi_pos
  rw [← sin_add_pi_div_two]
  have h := abs_lt.1 hz
  have := WRT.FigureEightAsymptotics.re_sin_pos (α := π * z + π / 2)
    (by simp; nlinarith [h.1]) (by simp; nlinarith [h.2])
  exact fun h => by simp [h] at this

/-- The real part of the critical point. -/
theorem re_shift (p : ℂ × ℂ) : (shift p).re = -(drop p).im / π := by
  rw [shift, div_ofReal_re, I_mul_re]

/-- The imaginary part of the half of the derivative. -/
theorem abs_im_drop_lt (hp : p ∈ domain) : |(drop p).im| < π / 2 := by
  have hπ := Real.pi_pos
  have h := hp.2
  rw [re_shift, abs_div, abs_neg, abs_of_pos hπ] at h
  have h2 : |(drop p).im| / π < 1 / 2 := by linarith [abs_nonneg p.1.re]
  rw [div_lt_iff₀ hπ] at h2
  linarith

/-- The half of the derivative is analytic. -/
theorem analyticAt_drop (hp : p ∈ domain) : AnalyticAt ℂ drop p := by
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => π * p.2) p := analyticAt_const.mul analyticAt_snd
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => π * p.1) p := analyticAt_const.mul analyticAt_fst
  have h4 : AnalyticAt ℂ (fun p : ℂ × ℂ => tan (π * p.2) * cos (π * p.1)) p :=
    ((analyticAt_sin.comp h2).div (analyticAt_cos.comp h2) (cos_ne_zero_of_abs_re_lt hp.1)).mul
      (analyticAt_cos.comp h3)
  exact (analyticAt_arsinh (abs_im_drop_lt hp)).fun_comp_of_eq h4 rfl

/-- The critical point is analytic. -/
theorem analyticAt_shift (hp : p ∈ domain) : AnalyticAt ℂ shift p :=
  (analyticAt_const.mul (analyticAt_drop hp)).div_const

/-- The domain of the rate is open. -/
theorem isOpen_domain : IsOpen domain := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h1 : ContinuousAt (fun p : ℂ × ℂ => |p.2.re|) p := by fun_prop
  have h2 : ContinuousAt (fun p : ℂ × ℂ => |p.1.re| + |(shift p).re|) p :=
    (ContinuousAt.abs (by fun_prop)).add
      (continuous_re.continuousAt.comp (analyticAt_shift hp).continuousAt).abs
  exact (h1.eventually_lt_const hp.1).and (h2.eventually_lt_const hp.2)

/-- The rate is analytic. -/
theorem analyticAt_rate (hp : p ∈ domain) : AnalyticAt ℂ rate p := by
  obtain ⟨h1, h2⟩ := re_add_shift_mem hp
  exact (((analyticAt_innerRate h1).fun_comp_of_eq (analyticAt_fst.add (analyticAt_shift hp))
    rfl).add ((analyticAt_innerRate h2).fun_comp_of_eq (analyticAt_fst.sub (analyticAt_shift hp))
    rfl)).sub ((analyticAt_const.mul (analyticAt_drop hp)).mul analyticAt_snd)

/-- The sines and cosines of the two octahedra. -/
theorem cos_mul_one_add_sin (x B : ℂ) :
    cos (x + B * I) * (1 + sin (x + -B * I)) = (cosh B + sin x) * (cos x - sinh B * I) ∧
      cos (x + -B * I) * (1 + sin (x + B * I)) = (cosh B + sin x) * (cos x + sinh B * I) ∧
      (1 + sin (x + B * I)) * (1 + sin (x + -B * I)) = (cosh B + sin x) ^ 2 ∧
      cos (x + B * I) * cos (x + -B * I) = (cosh B + sin x) * (cosh B - sin x) := by
  have h1 := cosh_sq_sub_sinh_sq B
  have h2 := sin_sq_add_cos_sq x
  simp only [cos_add_mul_I, sin_add_mul_I, cosh_neg, sinh_neg]
  generalize sin x = S at *
  generalize cos x = C at *
  generalize sinh B = s at *
  generalize cosh B = c at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination C * S * h1 + C * S * s ^ 2 * I_sq - c * s * I * h2
  · linear_combination C * S * h1 + C * S * s ^ 2 * I_sq + c * s * I * h2
  · linear_combination (S ^ 2 - 1) * h1 + s ^ 2 * h2 - C ^ 2 * s ^ 2 * I_sq
  · linear_combination c ^ 2 * h2 - S ^ 2 * h1 - S ^ 2 * s ^ 2 * I_sq

/-- The arguments of the two octahedra. -/
theorem pi_mul_add_shift (p : ℂ × ℂ) : π * (p.1 + shift p) = π * p.1 + drop p * I ∧
    π * (p.1 - shift p) = π * p.1 + -drop p * I := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [shift]
  constructor <;> field_simp
  ring

/-- The first partial derivative of the rate in closed form. -/
theorem exp_slope (hp : p ∈ domain) : cosh (drop p) + sin (π * p.1) ≠ 0 ∧
    cexp (slope p) * (cosh (drop p) + sin (π * p.1)) = cosh (drop p) - sin (π * p.1) := by
  obtain ⟨h1, h2⟩ := re_add_shift_mem hp
  obtain ⟨n1, e1⟩ := exp_innerSlope_mul h1
  obtain ⟨n2, e2⟩ := exp_innerSlope_mul h2
  obtain ⟨-, -, a3, a4⟩ := cos_mul_one_add_sin (π * p.1) (drop p)
  rw [(pi_mul_add_shift p).1] at n1 e1
  rw [(pi_mul_add_shift p).2] at n2 e2
  have h3 := mul_ne_zero n1 n2
  rw [a3] at h3
  have h4 : cosh (drop p) + sin (π * p.1) ≠ 0 := fun h => h3 (by rw [h]; simp)
  refine ⟨h4, mul_left_cancel₀ h4 ?_⟩
  rw [← a4, ← e1, ← e2, slope, exp_add]
  linear_combination -(cexp (innerSlope (p.1 + shift p)) * cexp (innerSlope (p.1 - shift p))) * a3

/-- **The critical equation** of the two octahedra. -/
theorem innerSlope_sub (hp : p ∈ domain) :
    innerSlope (p.1 + shift p) - innerSlope (p.1 - shift p) = -(2 * π * I * p.2) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_add_shift_mem hp
  obtain ⟨n1, e1⟩ := exp_innerSlope_mul h1
  obtain ⟨n2, e2⟩ := exp_innerSlope_mul h2
  obtain ⟨a1, a2, a3, -⟩ := cos_mul_one_add_sin (π * p.1) (drop p)
  rw [(pi_mul_add_shift p).1] at n1 e1
  rw [(pi_mul_add_shift p).2] at n2 e2
  have hv := cos_ne_zero_of_abs_re_lt hp.1
  have hs : sinh (drop p) * cos (π * p.2) = sin (π * p.2) * cos (π * p.1) := by
    rw [drop, sinh_arsinh, tan_eq_sin_div_cos]
    field_simp
  have h3 : cexp (innerSlope (p.1 + shift p) + π * p.2 * I) =
      cexp (innerSlope (p.1 - shift p) + -(π * p.2) * I) := by
    refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
    rw [exp_add, exp_add, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    linear_combination (cos (π * p.2) + sin (π * p.2) * I) *
      ((1 + sin (π * p.1 + -drop p * I)) * e1 + a1) - (cos (π * p.2) - sin (π * p.2) * I) *
      ((1 + sin (π * p.1 + drop p * I)) * e2 + a2) -
      2 * I * (cosh (drop p) + sin (π * p.1)) * hs
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
  have h4 := congrArg im hn
  have b1 := abs_le.1 (abs_im_innerSlope_le h1)
  have b2 := abs_le.1 (abs_im_innerSlope_le h2)
  have b3 := abs_lt.1 hp.1
  have e3 : (n * (2 * π * I) : ℂ).im = n * (2 * π) := by simp
  have e4 : (π * p.2 * I : ℂ).im = π * p.2.re := by simp
  have e5 : (-(π * p.2) * I : ℂ).im = -(π * p.2.re) := by simp
  rw [add_im, add_im, add_im, e3, e4, e5] at h4
  have h5 : n = 0 := by
    have h6 : (n : ℝ) < 1 := by
      by_contra! h
      nlinarith
    have h7 : -1 < (n : ℝ) := by
      by_contra! h
      nlinarith
    have h8 : n < 1 := by exact_mod_cast h6
    have h9 : -1 < n := by exact_mod_cast h7
    omega
  rw [h5] at hn
  push_cast at hn
  linear_combination hn

/-- **The derivative of the rate.** -/
theorem hasFDerivAt_rate (hp : p ∈ domain) :
    HasFDerivAt rate (slope p • ContinuousLinearMap.fst ℂ ℂ ℂ -
      (2 * drop p) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  obtain ⟨h1, h2⟩ := re_add_shift_mem hp
  have h3 := (analyticAt_drop hp).differentiableAt.hasFDerivAt
  have h4 : HasFDerivAt shift ((I / π) • fderiv ℂ drop p) p := by
    have := h3.const_smul (I / π)
    refine this.congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp only [shift, Pi.smul_apply, smul_eq_mul]
    ring
  have h5 := ((hasDerivAt_innerRate h1).comp_hasFDerivAt p (hasFDerivAt_fst.add h4)).add
    ((hasDerivAt_innerRate h2).comp_hasFDerivAt p (hasFDerivAt_fst.sub h4))
  have h6 := h5.sub ((h3.const_mul 2).mul hasFDerivAt_snd)
  refine h6.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have h7 := innerSlope_sub hp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h8 : (innerSlope (p.1 + shift p) - innerSlope (p.1 - shift p)) * (I / π) = 2 * p.2 := by
    rw [h7]
    field_simp
    linear_combination -p.2 * I_sq
  simp only [smul_add, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    ContinuousLinearMap.coe_snd', slope]
  linear_combination (fderiv ℂ drop p w) * h8

/-- The rate at the colours in the middle. -/
theorem rate_zero : rate 0 = 2 * innerRate 0 := by
  have h : drop 0 = 0 := by simp [drop, arsinh]
  rw [rate, shift, h]
  simp [two_mul]

/-- On the real line it is the real inverse hyperbolic sine. -/
theorem arsinh_ofReal (x : ℝ) : arsinh x = Real.arsinh x := by
  have h : 0 ≤ x + √(1 + x ^ 2) := by
    rw [← Real.exp_arsinh]
    exact (Real.exp_pos _).le
  rw [arsinh, Real.arsinh, ofReal_log h, Real.sqrt_eq_rpow]
  push_cast [ofReal_cpow (show 0 ≤ 1 + x ^ 2 by positivity)]
  rfl

/-- On the real colours the critical point is imaginary. -/
theorem drop_ofReal (x y : ℝ) :
    drop (x, y) = Real.arsinh (Real.tan (π * y) * Real.cos (π * x)) := by
  rw [drop, ← arsinh_ofReal]
  push_cast
  rfl

end DoubleTwist

end KashaevVolumeConjecture
