import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The saddle for the slope five

At `α = π/2 - 0.2171 - i log 2.0025`, `β = 0.2024 + i log 1.0276` the gradient of the potential
of slope `5` has components of absolute value at most `10⁻³`, and within `1/80` of this point
`Re (2 cot) ≥ 1/5`.  As the derivative of the potential is monotone this puts the saddle within
`1/80`, and convexity in the imaginary directions bounds the growth rate from below there.

## Main results

* `WRT.FigureEightAsymptotics.IsSaddle.five_bounds`: the bounds on the saddle and on the rate.
-/

noncomputable section

open Complex Set
open scoped Real ComplexConjugate

namespace WRT.FigureEightAsymptotics

open Hyperbolic (lobachevsky)

/-- The first Taylor polynomials of the arc tangent on either side. -/
theorem arctan_mem_Icc {w : ℝ} (hw : 0 ≤ w) :
    Real.arctan w ∈ Icc (w - w ^ 3 / 3) (w - w ^ 3 / 3 + w ^ 5 / 5) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => Real.arctan x - (x - x ^ 3 / 3))
      ((1 + x ^ 2)⁻¹ - (1 - x ^ 2)) x := fun x => by
    have := (Real.hasDerivAt_arctan' x).sub ((hasDerivAt_id x).sub
      ((hasDerivAt_pow 3 x).div_const 3))
    exact this.congr_deriv (by push_cast; ring)
  have h2 : ∀ x : ℝ, HasDerivAt (fun x => x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x)
      (1 - x ^ 2 + x ^ 4 - (1 + x ^ 2)⁻¹) x := fun x => by
    have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 5 x).div_const 5)).sub (Real.hasDerivAt_arctan' x)
    exact this.congr_deriv (by push_cast; ring)
  constructor
  · have := monotone_of_hasDerivAt_nonneg h1 (fun x => sub_nonneg.2 ?_) hw
    · simpa using this
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x ^ 2)]
  · have := monotone_of_hasDerivAt_nonneg h2 (fun x => sub_nonneg.2 ?_) hw
    · simpa using this
    · rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x ^ 3)]

/-- Bound of a logarithm by the Taylor polynomial of `log (1 - t)`. -/
theorem log_one_sub_mem_Icc {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    Real.log (1 - t) ∈
      Icc (-(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) - |t| ^ (n + 1) / (1 - |t|))
      (-(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) + |t| ^ (n + 1) / (1 - |t|)) := by
  have h := abs_le.1 (Real.abs_log_sub_add_sum_range_le ht n)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The sines and cosines used below. -/
theorem five_trig :
    Real.sin (2171 / 10000) ∈ Icc (0.215389 : ℝ) 0.2154 ∧
      Real.cos (2171 / 10000) ∈ Icc (0.976318 : ℝ) 0.97655 ∧
      Real.sin (253 / 1250) ∈ Icc (0.201014 : ℝ) 0.201022 ∧
      Real.cos (253 / 1250) ∈ Icc (0.979429 : ℝ) 0.979605 := by
  have a1 := abs_le.1 (Real.sin_bound (x := 2171 / 10000) (by norm_num [abs_le]))
  have a2 := abs_le.1 (Real.cos_bound (x := 2171 / 10000) (by norm_num [abs_le]))
  have a3 := abs_le.1 (Real.sin_bound (x := 253 / 1250) (by norm_num [abs_le]))
  have a4 := abs_le.1 (Real.cos_bound (x := 253 / 1250) (by norm_num [abs_le]))
  norm_num at a1 a2 a3 a4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The tangent of `0.2171` and the cotangent of `0.2024`. -/
theorem five_cot :
    Real.sin (2171 / 10000) / Real.cos (2171 / 10000) ∈ Icc (0.22055 : ℝ) 0.220626 ∧
      Real.cos (253 / 1250) / Real.sin (253 / 1250) ∈ Icc (4.8722 : ℝ) 4.8734 := by
  obtain ⟨⟨s1, s2⟩, ⟨c1, c2⟩, ⟨s3, s4⟩, ⟨c3, c4⟩⟩ := five_trig
  rw [mem_Icc, mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith),
    le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The approximate saddle, first coordinate. -/
def fiveAlpha : ℂ :=
  ((π / 2 - 2171 / 10000 : ℝ) : ℂ) + ((-Real.log (801 / 400) : ℝ) : ℂ) * I

/-- The approximate saddle, second coordinate. -/
def fiveBeta : ℂ := ((253 / 1250 : ℝ) : ℂ) + ((Real.log (2569 / 2500) : ℝ) : ℂ) * I

/-- The real part of the first coordinate. -/
@[simp] theorem fiveAlpha_re : fiveAlpha.re = π / 2 - 2171 / 10000 := by simp [fiveAlpha]
/-- The imaginary part of the first coordinate. -/
@[simp] theorem fiveAlpha_im : fiveAlpha.im = -Real.log (801 / 400) := by simp [fiveAlpha]
/-- The real part of the second coordinate. -/
@[simp] theorem fiveBeta_re : fiveBeta.re = 253 / 1250 := by simp [fiveBeta]
/-- The imaginary part of the second coordinate. -/
@[simp] theorem fiveBeta_im : fiveBeta.im = Real.log (2569 / 2500) := by simp [fiveBeta]

/-- The imaginary parts of the coordinates of the approximate saddle. -/
theorem five_im_mem :
    Real.log (801 / 400) ∈ Icc (0.694393 : ℝ) 0.6944 ∧
      Real.log (2569 / 2500) ∈ Icc (0.02722 : ℝ) 0.02723 := by
  have h := log_one_sub_mem_Icc (t := 1 - 801 / 800) (by norm_num [abs_lt]) 2
  have h' := log_one_sub_mem_Icc (t := 1 - 2569 / 2500) (by norm_num [abs_lt]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h h'
  norm_num at h h'
  have e : Real.log (801 / 400) = Real.log 2 + Real.log (801 / 800) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [e]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;>
    linarith [h.1, h.2, h'.1, h'.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The real parts of the gradient of the potential at the approximate saddle are small. -/
theorem five_gradient_re :
    |(lobDeriv fiveAlpha).re + 5 / 2 * (fiveBeta.im - fiveAlpha.im)| ≤ 1 / 1000 ∧
      |(lobDeriv fiveBeta).re - 5 / 2 * (fiveBeta.im - fiveAlpha.im)| ≤ 1 / 1000 := by
  obtain ⟨-, ⟨c1, c2⟩, ⟨s1, s2⟩, -⟩ := five_trig
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩⟩ := five_im_mem
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  rw [re_lobDeriv_eq (by simp; linarith) (by simp; linarith),
    re_lobDeriv_eq (by norm_num) (by simp; linarith), fiveAlpha_re, fiveAlpha_im, fiveBeta_re,
    fiveBeta_im, Real.sin_pi_div_two_sub, Real.sinh_neg, neg_sq, Real.sinh_log (by norm_num),
    Real.sinh_log (by norm_num), sub_neg_eq_add]
  set N₁ := 4 * (Real.cos (2171 / 10000) ^ 2 + ((801 / 400 - (801 / 400 : ℝ)⁻¹) / 2) ^ 2) with hN1
  set N₂ := 4 * (Real.sin (253 / 1250) ^ 2 + ((2569 / 2500 - (2569 / 2500 : ℝ)⁻¹) / 2) ^ 2) with hN2
  have n1 : N₁ ∈ Icc (6.0721 : ℝ) 6.074 := by
    have a1 := pow_le_pow_left₀ (by norm_num) c1 2
    have a2 := pow_le_pow_left₀ (by linarith) c2 2
    constructor <;> rw [hN1] <;> norm_num at a1 a2 ⊢ <;> linarith
  have n2 : N₂ ∈ Icc (0.164592 : ℝ) 0.164606 := by
    have a1 := pow_le_pow_left₀ (by norm_num) s1 2
    have a2 := pow_le_pow_left₀ (by linarith) s2 2
    constructor <;> rw [hN2] <;> norm_num at a1 a2 ⊢ <;> linarith
  have e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have g : ∀ y : ℝ, 0 < y → Real.log y = 3 * Real.log 2 + Real.log (1 - (1 - y / 8)) := by
    intro y hy
    rw [sub_sub_cancel, Real.log_div hy.ne' (by norm_num), e]; ring
  have u1 := log_one_sub_mem_Icc (t := 1 - 6.0721 / 8) (by norm_num [abs_lt]) 6
  have u2 := log_one_sub_mem_Icc (t := 1 - 6.074 / 8) (by norm_num [abs_lt]) 6
  have u3 := log_one_sub_mem_Icc (t := 1 - 6.075 / 8) (by norm_num [abs_lt]) 6
  have u4 := log_one_sub_mem_Icc (t := 1 - 6.0757 / 8) (by norm_num [abs_lt]) 6
  have m1 := Real.log_le_log (by norm_num) n1.1
  have m2 := Real.log_le_log (by linarith [n1.1]) n1.2
  have m3 : Real.log 6.075 ≤ -Real.log N₂ := by
    rw [← Real.log_inv]
    refine Real.log_le_log (by norm_num) ?_
    rw [le_inv_comm₀ (by norm_num) (by linarith [n2.1])]
    exact n2.2.trans (by norm_num)
  have m4 : -Real.log N₂ ≤ Real.log 6.0757 := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 (by linarith [n2.1])) ?_
    rw [inv_le_comm₀ (by linarith [n2.1]) (by norm_num)]
    exact le_trans (by norm_num) n2.1
  rw [g 6.0721 (by norm_num)] at m1
  rw [g 6.074 (by norm_num)] at m2
  rw [g 6.075 (by norm_num)] at m3
  rw [g 6.0757 (by norm_num)] at m4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at u1 u2 u3 u4
  norm_num at u1 u2 u3 u4 m1 m2 m3 m4
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [u1.1, u2.2, u3.1, u4.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The arc tangents at the approximate saddle. -/
theorem five_arctan :
    arg (Complex.sin fiveAlpha) ∈ Icc (-0.13181 : ℝ) (-0.13172) ∧
      arg (Complex.sin fiveBeta) ∈ Icc (0.13182 : ℝ) 0.13191 := by
  have hπ := Real.pi_gt_three
  rw [fiveAlpha, fiveBeta, arg_sin_eq_arctan (by linarith) (by linarith),
    arg_sin_eq_arctan (by norm_num) (by linarith), Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, Real.tanh_neg, mul_neg, Real.arctan_neg, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_log (by norm_num), Real.cosh_log (by norm_num),
    Real.sinh_log (by norm_num), Real.cosh_log (by norm_num)]
  set k := Real.sin (2171 / 10000) / Real.cos (2171 / 10000) with hk
  set l := Real.cos (253 / 1250) / Real.sin (253 / 1250) with hl
  obtain ⟨hk', hl'⟩ := five_cot
  rw [← hk] at hk'
  rw [← hl] at hl'
  set w₁ := k * (((801 / 400 - (801 / 400 : ℝ)⁻¹) / 2) / ((801 / 400 + (801 / 400 : ℝ)⁻¹) / 2))
    with hw1
  set w₂ := l * (((2569 / 2500 - (2569 / 2500 : ℝ)⁻¹) / 2) /
    ((2569 / 2500 + (2569 / 2500 : ℝ)⁻¹) / 2)) with hw2
  have b1 : w₁ ∈ Icc (0.132506 : ℝ) 0.132553 := by
    constructor <;> rw [hw1] <;> norm_num <;> linarith [hk'.1, hk'.2]
  have b2 : w₂ ∈ Icc (0.132617 : ℝ) 0.132652 := by
    constructor <;> rw [hw2] <;> norm_num <;> linarith [hl'.1, hl'.2]
  obtain ⟨a1, a2⟩ := arctan_mem_Icc (show (0 : ℝ) ≤ w₁ by linarith [b1.1])
  obtain ⟨a3, a4⟩ := arctan_mem_Icc (show (0 : ℝ) ≤ w₂ by linarith [b2.1])
  have p1 := pow_le_pow_left₀ (by norm_num) b1.1 3
  have p2 := pow_le_pow_left₀ (by linarith [b1.1]) b1.2 3
  have p3 := pow_le_pow_left₀ (by norm_num) b2.1 3
  have p4 := pow_le_pow_left₀ (by linarith [b2.1]) b2.2 3
  have p5 := pow_le_pow_left₀ (by linarith [b1.1]) b1.2 5
  have p6 := pow_le_pow_left₀ (by linarith [b2.1]) b2.2 5
  norm_num at p1 p2 p3 p4 p5 p6
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- The linear rate at the approximate saddle. -/
theorem five_rate :
    π + 5 * (fiveBeta.re - fiveAlpha.re) / 2 ∈ Icc (0.26335 : ℝ) 0.26336 := by
  simp only [fiveAlpha_re, fiveBeta_re]
  constructor <;> norm_num <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- The imaginary parts of the gradient at the approximate saddle are small. -/
theorem five_gradient_im :
    |(lobDeriv fiveAlpha).im - (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2)| ≤ 1 / 1000 ∧
      |(lobDeriv fiveBeta).im + (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2)| ≤ 1 / 1000 := by
  obtain ⟨a, b⟩ := five_arctan
  obtain ⟨c1, c2⟩ := five_rate
  rw [im_lobDeriv (by simp; linarith [Real.pi_gt_three]) (by simp; linarith [Real.pi_pos]),
    im_lobDeriv (by norm_num) (by simp; linarith [Real.pi_gt_three])]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Near the approximate saddle the cotangents have real part at least `1/10`. -/
theorem five_re_cot {z : ℂ} :
    (|z.re - fiveAlpha.re| ≤ 1 / 80 → |z.im - fiveAlpha.im| ≤ 1 / 80 →
      1 / 10 ≤ (Complex.cot z).re) ∧
    (|z.re - fiveBeta.re| ≤ 1 / 80 → |z.im - fiveBeta.im| ≤ 1 / 80 →
      1 / 10 ≤ (Complex.cot z).re) := by
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩⟩ := five_im_mem
  have hπ := Real.pi_gt_three
  constructor <;> intro hr hi <;> rw [← re_add_im z, re_cot_add_mul_I] <;>
    simp only [fiveAlpha_re, fiveAlpha_im, fiveBeta_re, fiveBeta_im] at hr hi <;>
    obtain ⟨r1, r2⟩ := abs_le.1 hr <;> obtain ⟨i1, i2⟩ := abs_le.1 hi
  · set v := π / 2 - z.re with hv
    have hv0 : 0.2046 ≤ v := by linarith
    have hv1 : v ≤ 0.2296 := by linarith
    have hs := (Real.sin_ge_sub_cube (show (0 : ℝ) ≤ v by linarith))
    have hc := Real.one_sub_sq_div_two_le_cos (x := v)
    have hsin : 0.2020 ≤ Real.sin v := by
      have := pow_le_pow_left₀ (by linarith) hv1 3
      norm_num at this ⊢; linarith
    have hcos : 0.9736 ≤ Real.cos v := by
      have := pow_le_pow_left₀ (by linarith) hv1 2
      norm_num at this ⊢; linarith
    have e1 : Real.sin z.re = Real.cos v := by rw [hv, Real.cos_pi_div_two_sub]
    have e2 : Real.cos z.re = Real.sin v := by rw [hv, Real.sin_pi_div_two_sub]
    rw [e1, e2]
    have hsh : Real.sinh z.im ^ 2 ≤ 0.6 := by
      have h0 : z.im ≤ 0 := by linarith
      rw [← neg_sq, ← Real.sinh_neg]
      refine le_trans (pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by linarith))
        ((Real.sinh_le_sinh.2 (show -z.im ≤ Real.log (2030 / 1000) from ?_))) 2) ?_
      · have h := log_one_sub_mem_Icc (t := 1 - 2030 / 2000) (by norm_num [abs_lt]) 2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
        norm_num at h
        have e : Real.log (2030 / 1000) = Real.log 2 + Real.log (203 / 200) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        norm_num at e ⊢
        linarith [h.1, Real.log_two_gt_d9]
      · rw [Real.sinh_log (by norm_num)]; norm_num
    have hd : Real.cos v ^ 2 + Real.sinh z.im ^ 2 ≤ 1.6 := by
      linarith [Real.cos_sq_add_sin_sq v, sq_nonneg (Real.sin v)]
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul hcos hsin (by norm_num) (by linarith)]
  · have hx0 : 0.1899 ≤ z.re := by linarith
    have hx1 : z.re ≤ 0.2149 := by linarith
    have hs := Real.sin_ge_sub_cube (show (0 : ℝ) ≤ z.re by linarith)
    have hs' := Real.sin_le (show (0 : ℝ) ≤ z.re by linarith)
    have hc := Real.one_sub_sq_div_two_le_cos (x := z.re)
    have hsin : 0.18 ≤ Real.sin z.re := by
      have := pow_le_pow_left₀ (by linarith) hx1 3
      norm_num at this ⊢; linarith
    have hcos : 0.97 ≤ Real.cos z.re := by
      have := pow_le_pow_left₀ (by linarith) hx1 2
      norm_num at this ⊢; linarith
    have hsh : Real.sinh z.im ^ 2 ≤ 0.01 := by
      rw [← sq_abs, Real.abs_sinh]
      have h4 : |z.im| ≤ 0.04 := abs_le.2 ⟨by linarith, by linarith⟩
      refine (pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (abs_nonneg _))
        (Real.sinh_le_sinh.2 h4) 2).trans ?_
      have h5 := Real.exp_bound_div_one_sub_of_interval (x := 0.04) (by norm_num) (by norm_num)
      have h6 := Real.add_one_le_exp (-0.04 : ℝ)
      have h7 : Real.sinh 0.04 ≤ 0.05 := by
        rw [Real.sinh_eq]; norm_num at h5 h6 ⊢; linarith
      exact (pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by norm_num)) h7 2).trans (by norm_num)
    have hd : Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 ≤ 0.07 := by
      nlinarith
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul hsin hcos (by norm_num) (by linarith)]

/-- Along a short segment from the approximate saddle the derivative of `lob` falls. -/
theorem five_re_lobDeriv_sub_le {z₀ h : ℂ} (hz : z₀.re ∈ Ioo (1 / 80) (π / 2 - 1 / 80))
    (hcot : ∀ z : ℂ, |z.re - z₀.re| ≤ 1 / 80 → |z.im - z₀.im| ≤ 1 / 80 →
      1 / 10 ≤ (Complex.cot z).re)
    (hh : ‖h‖ ≤ 1 / 80) :
    ((lobDeriv (z₀ + h) - lobDeriv z₀) * conj h).re ≤ -(normSq h / 5) := by
  set g : ℝ → ℝ := fun s => (lobDeriv (z₀ + s * h) * conj h).re + normSq h / 5 * s
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, |((z₀ + (s : ℂ) * h)).re - z₀.re| ≤ 1 / 80 ∧
      |((z₀ + (s : ℂ) * h)).im - z₀.im| ≤ 1 / 80 := fun s hs => by
    constructor
    · simp only [add_re, re_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ((abs_re_le_norm h).trans hh)
    · simp only [add_im, im_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ((abs_im_le_norm h).trans hh)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g
      ((-2 * Complex.cot (z₀ + s * h) * h * conj h).re + normSq h / 5) s := fun s hs => by
    obtain ⟨h1, -⟩ := hmem s hs
    obtain ⟨h1, h2⟩ := abs_le.1 h1
    have hl : HasDerivAt (fun w : ℂ => z₀ + w * h) h (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const h).const_add z₀
    exact ((((hasDerivAt_lobDeriv (by linarith [hz.1]) (by linarith [hz.2, Real.pi_pos])).comp
      (s : ℂ) hl).mul_const (conj h)).real_of_complex.add
        ((hasDerivAt_id s).const_mul (normSq h / 5))).congr_deriv (by simp)
  have hanti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (interior_subset hs)).differentiableAt).differentiableWithinAt)
      fun s hs => ?_
    rw [(hd s (interior_subset hs)).deriv, mul_assoc, mul_conj, re_mul_ofReal]
    obtain ⟨h1, h2⟩ := hmem s (interior_subset hs)
    have := mul_le_mul_of_nonneg_right (hcot _ h1 h2) (normSq_nonneg h)
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, ofReal_zero, zero_mul, add_zero, mul_zero, ofReal_one, one_mul, mul_one] at this
  rw [sub_mul, sub_re]
  linarith

/-- The saddle of slope five is near the approximate saddle. -/
theorem IsSaddle.five_norm_sub_le {α β : ℂ} (h : IsSaddle 5 α β) :
    normSq (α - fiveAlpha) + normSq (β - fiveBeta) ≤ (1 / 80) ^ 2 := by
  by_contra hbig
  rw [not_le] at hbig
  set D := Real.sqrt (normSq (α - fiveAlpha) + normSq (β - fiveBeta)) with hD
  have hD2 : D ^ 2 = normSq (α - fiveAlpha) + normSq (β - fiveBeta) :=
    Real.sq_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
  have hD0 : 1 / 80 < D := Real.lt_sqrt_of_sq_lt hbig
  set τ : ℝ := 1 / (80 * D) with hτ
  have hτ0 : 0 < τ := div_pos one_pos (mul_pos (by norm_num) (by linarith))
  have hτD : τ * D = 1 / 80 := by rw [hτ]; field_simp
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one (by linarith)]; linarith
  have hπ := Real.pi_gt_three
  have hwa : (fiveAlpha + τ * (α - fiveAlpha)).re ∈ Ioo 0 (π / 2) := by
    have := (convex_Ioo 0 (π / 2)).add_smul_sub_mem (x := fiveAlpha.re) (y := α.re)
      (by rw [mem_Ioo, fiveAlpha_re]; constructor <;> linarith) h.re_mem_left ⟨hτ0.le, hτ1.le⟩
    simpa using this
  have hwb : (fiveBeta + τ * (β - fiveBeta)).re ∈ Ioo 0 (π / 2) := by
    have := (convex_Ioo 0 (π / 2)).add_smul_sub_mem (x := fiveBeta.re) (y := β.re)
      (by rw [mem_Ioo, fiveBeta_re]; constructor <;> [norm_num; linarith]) h.re_mem_right
      ⟨hτ0.le, hτ1.le⟩
    simpa using this
  -- monotonicity from the segment to the saddle
  have k1 := re_lobDeriv_sub_mul_conj_nonpos hwa h.re_mem_left
  have k2 := re_lobDeriv_sub_mul_conj_nonpos hwb h.re_mem_right
  -- and on the short segment
  have hn : ∀ d : ℂ, normSq d ≤ D ^ 2 → ‖(τ : ℂ) * d‖ ≤ 1 / 80 := fun d hd => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le, ← hτD]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    rw [Complex.norm_def]
    exact (Real.sqrt_le_left (by linarith)).2 hd
  have m1 := five_re_lobDeriv_sub_le (z₀ := fiveAlpha) (h := τ * (α - fiveAlpha))
    (by simp; constructor <;> linarith) (fun z => five_re_cot.1)
    (hn _ (by linarith [normSq_nonneg (β - fiveBeta)]))
  have m2 := five_re_lobDeriv_sub_le (z₀ := fiveBeta) (h := τ * (β - fiveBeta))
    (by simp; constructor <;> [norm_num; linarith]) (fun z => five_re_cot.2)
    (hn _ (by linarith [normSq_nonneg (α - fiveAlpha)]))
  obtain ⟨hA1, hB1⟩ := five_gradient_re
  obtain ⟨hA2, hB2⟩ := five_gradient_im
  have e1 := congrArg Complex.re h.deriv_left
  have e2 := congrArg Complex.im h.deriv_left
  have e3 := congrArg Complex.re h.deriv_right
  have e4 := congrArg Complex.im h.deriv_right
  simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, conj_re, conj_im, normSq_apply,
    div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, I_re, I_im, zero_re, zero_im,
    Int.cast_ofNat, re_ofNat, im_ofNat, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
    one_mul, mul_one, mul_neg] at e1 e2 e3 e4 k1 k2 m1 m2 hD2
  set ga := lobDeriv (fiveAlpha + τ * (α - fiveAlpha))
  set gb := lobDeriv (fiveBeta + τ * (β - fiveBeta))
  set a := α.re - fiveAlpha.re with ha
  set a' := α.im - fiveAlpha.im with ha'
  set b := β.re - fiveBeta.re with hb
  set b' := β.im - fiveBeta.im with hb'
  -- the increment of the gradient against the increment of the point
  have i1 : (1 - τ) * (((lobDeriv α).re - ga.re) * a + ((lobDeriv α).im - ga.im) * a') ≤ 0 := by
    refine le_of_eq_of_le ?_ k1
    rw [ha, ha']; ring
  have i2 : (1 - τ) * (((lobDeriv β).re - gb.re) * b + ((lobDeriv β).im - gb.im) * b') ≤ 0 := by
    refine le_of_eq_of_le ?_ k2
    rw [hb, hb']; ring
  have j1 := nonpos_of_mul_nonpos_right i1 (sub_pos.2 hτ1)
  have j2 := nonpos_of_mul_nonpos_right i2 (sub_pos.2 hτ1)
  have hK : τ * (((lobDeriv α).re - (lobDeriv fiveAlpha).re) * a +
      ((lobDeriv α).im - (lobDeriv fiveAlpha).im) * a' +
      (((lobDeriv β).re - (lobDeriv fiveBeta).re) * b +
        ((lobDeriv β).im - (lobDeriv fiveBeta).im) * b')) ≤ τ * -(τ * D ^ 2 / 5) := by
    rw [hD2]
    linarith [mul_nonpos_of_nonneg_of_nonpos hτ0.le (add_nonpos j1 j2)]
  have hid : ((lobDeriv α).re - (lobDeriv fiveAlpha).re) * a +
      ((lobDeriv α).im - (lobDeriv fiveAlpha).im) * a' +
      (((lobDeriv β).re - (lobDeriv fiveBeta).re) * b +
        ((lobDeriv β).im - (lobDeriv fiveBeta).im) * b') =
      -(((lobDeriv fiveAlpha).re + 5 / 2 * (fiveBeta.im - fiveAlpha.im)) * a +
      ((lobDeriv fiveAlpha).im - (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2)) * a' +
      ((lobDeriv fiveBeta).re - 5 / 2 * (fiveBeta.im - fiveAlpha.im)) * b +
      ((lobDeriv fiveBeta).im + (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2)) * b') := by
    rw [ha, ha', hb, hb']
    linear_combination a * e1 + a' * e2 + b * e3 + b' * e4
  have key := le_of_mul_le_mul_left hK hτ0
  rw [hid, neg_le_neg_iff] at key
  have hle : ∀ g d : ℝ, |g| ≤ 1 / 1000 → g * d ≤ 1 / 1000 * |d| := fun g d hg =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg d))
  have hsum : |a| + |a'| + |b| + |b'| ≤ 2 * D := by
    have h4 : ∀ u v w z : ℝ, (u + v + w + z) ^ 2 ≤ 4 * (u * u + v * v + (w * w + z * z)) :=
      fun u v w z => by
        linarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (u - z), sq_nonneg (v - w),
          sq_nonneg (v - z), sq_nonneg (w - z)]
    have := h4 (|a|) (|a'|) (|b|) (|b'|)
    simp only [abs_mul_abs_self, ← hD2] at this
    exact (abs_le_of_sq_le_sq' (this.trans_eq (by ring)) (by linarith)).2
  have : τ * D ^ 2 / 5 = D / 400 := by rw [pow_two, ← mul_assoc, hτD]; ring
  linarith [hle _ a hA1, hle _ a' hA2, hle _ b hB1, hle _ b' hB2]

/-- The height above a point of the lower half of the strip, from below. -/
theorem le_height {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ π / 2) {s : ℝ} (hs : 0 ≤ s) :
    2 * lobachevsky x + 2 * (Real.cos x / Real.sin x) *
        (1 - (Real.cos x / Real.sin x) ^ 2 * Real.tanh s ^ 2 / 3) * Real.log (Real.cosh s) ≤
      height x s := by
  have hπ := Real.pi_pos
  set k := Real.cos x / Real.sin x
  have hk : 0 ≤ k := div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h₁⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi h₀.le (by linarith))
  set A := 1 - k ^ 2 * Real.tanh s ^ 2 / 3
  have htanh : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.tanh u := fun u hu => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hu) (Real.cosh_pos u).le
  have hd : ∀ u : ℝ, HasDerivAt (fun u => height x u - 2 * k * A * Real.log (Real.cosh u))
      (2 * Real.arctan (k * Real.tanh u) - 2 * k * A * Real.tanh u) u := fun u => by
    refine ((hasDerivAt_height_snd h₀ (by linarith) u).sub
      (((Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne').const_mul (2 * k * A))).congr_deriv ?_
    rw [arg_sin_eq_arctan h₀ (by linarith), ← Real.tanh_eq_sinh_div_cosh]
  have hmono : MonotoneOn (fun u => height x u - 2 * k * A * Real.log (Real.cosh u)) (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hd u).deriv, sub_nonneg]
    have h0 := htanh u hu.1.le
    have hw := (arctan_mem_Icc (mul_nonneg hk h0)).1
    have hsq : Real.tanh u ^ 2 ≤ Real.tanh s ^ 2 :=
      pow_le_pow_left₀ h0 (by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos s)]
        have := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hu.2.le)
        rw [Real.sinh_sub] at this
        linarith) 2
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg hk h0) (sq_nonneg k))
    have e : k * Real.tanh u * A =
        k * Real.tanh u - k * Real.tanh u * k ^ 2 * Real.tanh s ^ 2 / 3 := by
      simp only [A]; ring
    have e' : (k * Real.tanh u) ^ 3 = k * Real.tanh u * k ^ 2 * Real.tanh u ^ 2 := by ring
    linarith
  have := hmono (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
  simp only [height_zero_right, Real.cosh_zero, Real.log_one, mul_zero, sub_zero] at this
  linarith

/-- Lobachevsky's function at the real parts of the approximate saddle, from below. -/
theorem five_lobachevsky :
    1.0692 ≤ 2 * lobachevsky (π / 2 - 2171 / 10000) + 2 * lobachevsky (253 / 1250) := by
  have hdup := Hyperbolic.two_mul_lobachevsky_sub_two_mul (2171 / 10000)
  have t1 := (Hyperbolic.lobachevsky_bounds (θ := 2171 / 10000) (by norm_num) (by norm_num)).1
  have t2 := (Hyperbolic.lobachevsky_bounds (θ := 2 * (2171 / 10000)) (by norm_num) (by norm_num)).2
  have t3 := (Hyperbolic.lobachevsky_bounds (θ := 253 / 1250) (by norm_num) (by norm_num)).1
  have g1 := log_one_sub_mem_Icc (t := 1 - 2 * (2 * (2171 / 10000))) (by norm_num [abs_lt]) 6
  have g2 := log_one_sub_mem_Icc (t := 1 - 2 * (2 * (253 / 1250))) (by norm_num [abs_lt]) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g1 g2
  norm_num at g1 g2
  have e1 : Real.log (2171 / 2500) = Real.log 2 + Real.log (2171 / 5000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e2 : Real.log (506 / 625) = Real.log 2 + Real.log (253 / 625) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num at hdup t1 t2 t3 e1 e2 ⊢
  linarith [g1.1, g1.2, g2.1, g2.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The logarithms of the hyperbolic cosines at the approximate saddle, from below. -/
theorem five_log_cosh :
    0.22385 ≤ Real.log ((801 / 400 + (801 / 400 : ℝ)⁻¹) / 2) ∧
      0.00036 ≤ Real.log ((2569 / 2500 + (2569 / 2500 : ℝ)⁻¹) / 2) := by
  have g3 := log_one_sub_mem_Icc (t := 1 - 10000 / 12509) (by norm_num [abs_lt]) 7
  have g4 := log_one_sub_mem_Icc (t := 1 - 2702 / 2703) (by norm_num [abs_lt]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g3 g4
  norm_num at g3 g4
  set C₁ := Real.log ((801 / 400 + (801 / 400 : ℝ)⁻¹) / 2) with hC1
  set C₂ := Real.log ((2569 / 2500 + (2569 / 2500 : ℝ)⁻¹) / 2) with hC2
  have hC1' : 0.22385 ≤ C₁ := by
    have : Real.log (12509 / 10000) ≤ C₁ := Real.log_le_log (by norm_num) (by norm_num)
    have e : Real.log (12509 / 10000) = -Real.log (10000 / 12509) := by
      rw [← Real.log_inv]; norm_num
    norm_num at e ⊢
    linarith [g3.2]
  have hC2' : 0.00036 ≤ C₂ := by
    have : Real.log (2703 / 2702) ≤ C₂ := Real.log_le_log (by norm_num) (by norm_num)
    have e : Real.log (2703 / 2702) = -Real.log (2702 / 2703) := by
      rw [← Real.log_inv]; norm_num
    norm_num at e ⊢
    linarith [g4.2]
  exact ⟨hC1', hC2'⟩

/-- The two corrections of the heights at the approximate saddle, from below. -/
theorem five_corrections {k l C₁ C₂ : ℝ} (hk : k ∈ Icc (0.22055 : ℝ) 0.220626)
    (hl : l ∈ Icc (4.8722 : ℝ) 4.8734) (h₁ : 0.22385 ≤ C₁) (h₂ : 0.00036 ≤ C₂) :
    0.09803 ≤ 2 * k * (1 - k ^ 2 * (((801 / 400 - (801 / 400 : ℝ)⁻¹) / 2) /
        ((801 / 400 + (801 / 400 : ℝ)⁻¹) / 2)) ^ 2 / 3) * C₁ ∧
      0.0034 ≤ 2 * l * (1 - l ^ 2 * (((2569 / 2500 - (2569 / 2500 : ℝ)⁻¹) / 2) /
        ((2569 / 2500 + (2569 / 2500 : ℝ)⁻¹) / 2)) ^ 2 / 3) * C₂ := by
  have hk2 := pow_le_pow_left₀ (by linarith [hk.1]) hk.2 2
  have hl2 := pow_le_pow_left₀ (by linarith [hl.1]) hl.2 2
  norm_num at hk2 hl2 ⊢
  have k1 : 0.438 ≤ 2 * k * (1 - k ^ 2 * (481601 / 801601 * (481601 / 801601)) / 3) := by
    nlinarith [hk.1, hk.2]
  have l1 : 9.6 ≤ 2 * l * (1 - l ^ 2 * (349761 / 12849761 * (349761 / 12849761)) / 3) := by
    nlinarith [hl.1, hl.2]
  have m1 := mul_le_mul k1 h₁ (by norm_num) (le_trans (by norm_num) k1)
  have m2 := mul_le_mul l1 h₂ (by norm_num) (le_trans (by norm_num) l1)
  norm_num at m1 m2
  constructor <;> linarith

/-- The rate at the approximate saddle, from below. -/
theorem five_value :
    0.9802 ≤ height fiveAlpha.re fiveAlpha.im + height fiveBeta.re fiveBeta.im -
      (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2) * (fiveBeta.im - fiveAlpha.im) := by
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩⟩ := five_im_mem
  obtain ⟨r1, r2⟩ := five_rate
  have hπ := Real.pi_gt_three
  simp only [fiveAlpha_re, fiveAlpha_im, fiveBeta_re, fiveBeta_im] at r1 r2 ⊢
  rw [height_neg (by constructor <;> linarith)]
  have hA := le_height (x := π / 2 - 2171 / 10000) (by linarith) (by linarith)
    (s := Real.log (801 / 400)) (by linarith)
  have hB := le_height (x := 253 / 1250) (by norm_num) (by linarith)
    (s := Real.log (2569 / 2500)) (by linarith)
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_log (by norm_num), Real.cosh_log (by norm_num)] at hA
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_log (by norm_num), Real.cosh_log (by norm_num)] at hB
  set k := Real.sin (2171 / 10000) / Real.cos (2171 / 10000) with hk
  set l := Real.cos (253 / 1250) / Real.sin (253 / 1250) with hl
  obtain ⟨hk', hl'⟩ := five_cot
  rw [← hk] at hk'
  rw [← hl] at hl'
  obtain ⟨hC1, hC2⟩ := five_log_cosh
  obtain ⟨hk1, hl1⟩ := five_corrections hk' hl' hC1 hC2
  have hlin := mul_le_mul r2 (show Real.log (2569 / 2500) - -Real.log (801 / 400) ≤ 0.72163 by
    linarith) (by linarith) (by norm_num)
  linarith [five_lobachevsky]

/-- **The saddle of slope five.** -/
theorem IsSaddle.five_bounds {α β : ℂ} (h : IsSaddle 5 α β) :
    α.im ∈ Icc (-71 / 100) (-67 / 100) ∧ β.im ∈ Icc (1 / 100) (4 / 100) ∧
      49 / 50 ≤ (potential 5 α β).re := by
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩⟩ := five_im_mem
  have hπ := Real.pi_gt_three
  have hd := h.five_norm_sub_le
  rw [normSq_apply, normSq_apply, sub_im, sub_im, sub_re, sub_re] at hd
  have hn := mul_self_nonneg (α.re - fiveAlpha.re)
  have hm := mul_self_nonneg (β.re - fiveBeta.re)
  have ha : |α.im - fiveAlpha.im| ≤ 1 / 80 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    linarith [mul_self_nonneg (β.im - fiveBeta.im), pow_two (α.im - fiveAlpha.im)]
  have hb : |β.im - fiveBeta.im| ≤ 1 / 80 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    linarith [mul_self_nonneg (α.im - fiveAlpha.im), pow_two (β.im - fiveBeta.im)]
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  simp only [fiveAlpha_im, fiveBeta_im] at a1 a2 b1 b2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  -- the top of the section through the saddle, and the tangent below it
  have hA : fiveAlpha.re ∈ Ioo 0 (π / 2) := by
    rw [mem_Ioo, fiveAlpha_re]; constructor <;> linarith
  have hB : fiveBeta.re ∈ Ioo 0 (π / 2) := by
    rw [mem_Ioo, fiveBeta_re]; constructor <;> [norm_num; linarith]
  have htop : (potential 5 (fiveAlpha.re + α.im * I) (fiveBeta.re + β.im * I)).re ≤
      (potential 5 α β).re := by
    by_cases he : (fiveAlpha.re, fiveBeta.re) = (α.re, β.re)
    · rw [Prod.mk.injEq] at he
      rw [he.1, he.2, re_add_im, re_add_im]
    · exact (h.re_potential_lt_of_ne hA hB he).le
  rw [re_potential 5 (by simpa using hA.1) (by simp; linarith) (by simp)
    (by simp; linarith)] at htop
  simp only [potentialBound, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, zero_add, add_zero, Int.cast_ofNat,
    envelope_of_nonneg hA.1.le, envelope_of_nonneg hB.1.le] at htop
  have tangent : ∀ z : ℂ, z.re ∈ Ioo 0 (π / 2) → ∀ t : ℝ,
      height z.re z.im - (lobDeriv z).im * (t - z.im) ≤ height z.re t := by
    intro z hz t
    have h1 : z.re < π := by linarith [hz.2]
    have hd : HasDerivAt (height z.re) (-(lobDeriv z).im) z.im := by
      have hd := hasDerivAt_height_snd hz.1 h1 z.im
      rw [re_add_im] at hd
      refine hd.congr_deriv ?_
      rw [WRT.FigureEightAsymptotics.im_lobDeriv hz.1 h1]
      ring
    have hc := convexOn_height (Ioo_subset_Icc_self hz)
    rcases lt_trichotomy z.im t with hlt | rfl | hgt
    · have := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hlt hd
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · simp
    · have := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) hgt hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  have tA := tangent fiveAlpha hA α.im
  have tB := tangent fiveBeta hB β.im
  obtain ⟨gA, gB⟩ := five_gradient_im
  have pA := (le_abs_self _).trans_eq (abs_mul
    ((lobDeriv fiveAlpha).im - (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2))
    (α.im - fiveAlpha.im))
  have pB := (le_abs_self _).trans_eq (abs_mul
    ((lobDeriv fiveBeta).im + (π + 5 * (fiveBeta.re - fiveAlpha.re) / 2))
    (β.im - fiveBeta.im))
  have qA := mul_le_mul gA ha (abs_nonneg _) (by norm_num)
  have qB := mul_le_mul gB hb (abs_nonneg _) (by norm_num)
  linarith [five_value]

end WRT.FigureEightAsymptotics

end
