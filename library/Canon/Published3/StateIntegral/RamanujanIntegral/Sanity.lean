/-
Tests for the beta integral of Faddeev's quantum dilogarithm.
-/
import Canon.Published3.StateIntegral.RamanujanIntegral
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.StateIntegral.BetaKappa

/-!
# Tests for the beta integral of Faddeev's quantum dilogarithm

* The constant has modulus one for real `b`, its value at `b = 1` is `exp (5 π i / 12)`, and it
  enters the inversion relation of the quantum dilogarithm.
* The integral has the value given by the closed form, which can be written in a second way.
* For parameters which differ by `i b` the quotient of quantum dilogarithms is
  `1 / (1 + exp (2πbx))`, and the closed form is the classical value of its Fourier integral.
* With equal parameters the closed form is zero.
-/

namespace Published3.RamanujanIntegralSanity

open Complex MeasureTheory
open scoped Real

/-! ### The constant -/

/-- The square of the point `c_b`. -/
theorem dilogarithmPole_sq {b : ℂ} (hb : b ≠ 0) :
    dilogarithmPole b ^ 2 = -(b ^ 2 + (b ^ 2)⁻¹ + 2) / 4 := by
  rw [dilogarithmPole, div_pow, mul_pow, I_sq]
  field_simp
  ring

/-- The constant for a real parameter. -/
theorem ramanujanConstant_ofReal {b : ℝ} (hb : b ≠ 0) :
    ramanujanConstant b = exp (((π * ((b ^ 2 + (b ^ 2)⁻¹ + 3) / 12) : ℝ) : ℂ) * I) := by
  rw [ramanujanConstant, dilogarithmPole_sq (ofReal_ne_zero.2 hb)]
  congr 1
  push_cast
  ring

/-- For a real parameter the constant is a phase. -/
theorem norm_ramanujanConstant {b : ℝ} (hb : b ≠ 0) : ‖ramanujanConstant b‖ = 1 := by
  rw [ramanujanConstant_ofReal hb, norm_exp_ofReal_mul_I]

/-- The constant at `b = 1` is `exp (5 π i / 12)`. -/
theorem ramanujanConstant_one : ramanujanConstant 1 = exp (((5 * π / 12 : ℝ) : ℂ) * I) := by
  have := ramanujanConstant_ofReal one_ne_zero
  rw [ofReal_one] at this
  rw [this]
  congr 3
  norm_num
  ring

/-- **The inversion relation**: `Φ_b(x) Φ_b(-x) = exp (π i x²) / ζ_inv` with
`ζ_inv = exp (π i c_b²) ζ_o²`. -/
theorem faddeevPhiC_mul_neg {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    faddeevPhiC b x * faddeevPhiC b (-x : ℂ) =
      (exp (π * I * dilogarithmPole b ^ 2) * ramanujanConstant b ^ 2)⁻¹ *
        exp (π * I * (x : ℂ) ^ 2) := by
  have h0 : b ≠ 0 := ne_zero_of_re_pos hb
  rw [AndersenKashaev.faddeevPhiC_mul_neg hb]
  congr 1
  rw [ramanujanConstant, ← exp_nat_mul, ← exp_add, ← exp_neg, dilogarithmPole_sq h0]
  congr 1
  push_cast
  ring

/-! ### The closed form -/

/-- Nothing changes if `b` is replaced by its inverse. -/
theorem ramanujan_inv {b : ℂ} (hb : 0 < b.re) (u v w : ℂ) :
    ramanujanConstant b⁻¹ = ramanujanConstant b ∧
      ramanujanIntegral b⁻¹ u v w = ramanujanIntegral b u v w ∧
      ramanujanValue b⁻¹ u v w = ramanujanValue b u v w := by
  have hp : dilogarithmPole b⁻¹ = dilogarithmPole b := by
    simp only [dilogarithmPole, inv_inv, add_comm b⁻¹ b]
  have hc : ramanujanConstant b⁻¹ = ramanujanConstant b := by simp only [ramanujanConstant, hp]
  refine ⟨hc, ?_, ?_⟩
  · simp only [ramanujanIntegral, AndersenKashaev.faddeevPhiC_inv_of_re_pos hb]
  · simp only [ramanujanValue, hp, hc, AndersenKashaev.faddeevPhiC_inv_of_re_pos hb]

/-- The point `c_b` for a real parameter. -/
theorem dilogarithmPole_ofReal (b : ℝ) :
    dilogarithmPole b = (StateIntegral.phiHalfWidth b : ℂ) * I := by
  rw [dilogarithmPole, StateIntegral.phiHalfWidth]
  push_cast
  ring

/-- The inversion relation in the strip, for a real parameter. -/
theorem faddeevPhi_eq_div {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < StateIntegral.phiHalfWidth b) :
    faddeevPhi b (-z) = (exp (π * I * dilogarithmPole b ^ 2) * ramanujanConstant b ^ 2)⁻¹ *
      exp (π * I * z ^ 2) / faddeevPhi b z := by
  have h := faddeevPhiC_mul_neg (b := b) (by simpa using hb) 0
  simp only [ofReal_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, exp_zero, mul_one, AndersenKashaev.faddeevPhiC_ofReal hb] at h
  rw [eq_div_iff (StateIntegral.faddeevPhi_ne_zero' hb hz), ← h, mul_comm,
    StateIntegral.faddeevPhi_mul_neg' hb hz, sq]

/-- **The second closed form**:
`exp (-2 π i w (u - c_b)) Φ_b(v - u - w + c_b) / (ζ_o Φ_b(v - u + c_b) Φ_b(-w - c_b))`. -/
theorem ramanujanValue_eq {b : ℝ} (hb : 0 < b) {u v w : ℂ}
    (hd : u.im - v.im < 2 * StateIntegral.phiHalfWidth b) (hw : w.im < 0)
    (hw' : v.im - u.im < w.im) :
    ramanujanValue b u v w =
      (ramanujanConstant b)⁻¹ * exp (-2 * π * I * w * (u - dilogarithmPole b)) *
        faddeevPhi b (v - u - w + dilogarithmPole b) /
          (faddeevPhi b (v - u + dilogarithmPole b) * faddeevPhi b (-w - dilogarithmPole b)) := by
  have hp := StateIntegral.phiHalfWidth_pos hb
  have hi : (dilogarithmPole b).im = StateIntegral.phiHalfWidth b := by
    rw [dilogarithmPole_ofReal]
    simp
  have e1 := faddeevPhi_eq_div hb (z := u - v + w - dilogarithmPole b) (by
    simp only [sub_im, add_im, hi, abs_lt]; constructor <;> linarith)
  have e2 := faddeevPhi_eq_div hb (z := u - v - dilogarithmPole b) (by
    simp only [sub_im, hi, abs_lt]; constructor <;> linarith)
  have e3 := faddeevPhi_eq_div hb (z := w + dilogarithmPole b) (by
    simp only [add_im, hi, abs_lt]; constructor <;> linarith)
  have n1 := StateIntegral.faddeevPhi_ne_zero' hb (z := u - v + w - dilogarithmPole b) (by
    simp only [sub_im, add_im, hi, abs_lt]; constructor <;> linarith)
  have n2 := StateIntegral.faddeevPhi_ne_zero' hb (z := u - v - dilogarithmPole b) (by
    simp only [sub_im, hi, abs_lt]; constructor <;> linarith)
  have n3 := StateIntegral.faddeevPhi_ne_zero' hb (z := w + dilogarithmPole b) (by
    simp only [add_im, hi, abs_lt]; constructor <;> linarith)
  simp only [ramanujanValue, AndersenKashaev.faddeevPhiC_ofReal hb]
  set c := dilogarithmPole b
  rw [show v - u - w + c = -(u - v + w - c) by ring, show v - u + c = -(u - v - c) by ring,
    show -w - c = -(w + c) by ring, e1, e2, e3]
  have n4 : ramanujanConstant b ≠ 0 := exp_ne_zero _
  have key : exp (π * I * c ^ 2) * exp (-2 * π * I * w * (u - c)) *
      exp (π * I * (u - v + w - c) ^ 2) =
      exp (-2 * π * I * w * (v + c)) * exp (π * I * (u - v - c) ^ 2) *
        exp (π * I * (w + c) ^ 2) := by
    simp only [← exp_add]
    congr 1
    ring
  have k1 := exp_ne_zero (π * I * c ^ 2)
  have k2 := exp_ne_zero (π * I * (u - v - c) ^ 2)
  have k3 := exp_ne_zero (π * I * (w + c) ^ 2)
  generalize exp (π * I * c ^ 2) = C at *
  generalize exp (-2 * π * I * w * (u - c)) = E1 at *
  generalize exp (-2 * π * I * w * (v + c)) = E2 at *
  generalize exp (π * I * (u - v + w - c) ^ 2) = A at *
  generalize exp (π * I * (u - v - c) ^ 2) = B at *
  generalize exp (π * I * (w + c) ^ 2) = D at *
  field_simp
  linear_combination (-1 : ℂ) * key

/-- **The value of the beta integral**: the integral converges to the closed form, for real `b` and
parameters in the strip. -/
theorem ramanujanIntegral_eq_ramanujanValue {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) {u v w : ℂ}
    (hu : |u.im| < (b + b⁻¹) / 2) (hv : |v.im| < (b + b⁻¹) / 2) (hw : w.im < 0)
    (hw' : v.im - u.im < w.im) : ramanujanIntegral b u v w = ramanujanValue b u v w := by
  wlog h1 : b < 1 generalizing b
  · have h := this (b := b⁻¹) (inv_pos.2 hb) (inv_eq_one.not.2 hb1)
      (by rwa [inv_inv, add_comm]) (by rwa [inv_inv, add_comm])
      (inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h1) hb1.symm))
    have hi := ramanujan_inv (b := b) (by simpa using hb) u v w
    rwa [ofReal_inv, hi.2.1, hi.2.2] at h
  have hd : b < u.im - v.im ∨ u.im - v.im < b⁻¹ :=
    (lt_or_ge b (u.im - v.im)).imp id fun h => h.trans_lt (h1.trans (one_lt_inv₀ hb |>.2 h1))
  have h := StateIntegral.betaIntegral_eq hb hd hu hv hw (by linarith)
  have hk : StateIntegral.betaKappa b = (ramanujanConstant b)⁻¹ := by
    rw [StateIntegral.betaKappa_eq hb h1.le, ramanujanConstant_ofReal hb.ne', ← exp_neg]
    congr 1
    push_cast
    ring
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
  rw [ramanujanValue_eq hb (by rw [StateIntegral.phiHalfWidth]; linarith) hw hw',
    dilogarithmPole_ofReal]
  rw [StateIntegral.betaValue, hk, show v - u + StateIntegral.phiHalfWidth b * I - w =
    v - u - w + StateIntegral.phiHalfWidth b * I by ring] at h
  rw [← h]
  simp only [ramanujanIntegral, StateIntegral.betaIntegral, StateIntegral.betaIntegrand,
    AndersenKashaev.faddeevPhiC_ofReal hb]

/-- A translation of both parameters changes the integral by a phase at real frequencies. -/
theorem ramanujanIntegral_add (b u v w : ℂ) (s : ℝ) :
    ramanujanIntegral b (u + s) (v + s) w =
      exp (-2 * π * I * w * s) * ramanujanIntegral b u v w := by
  rw [ramanujanIntegral, ramanujanIntegral, ← integral_add_right_eq_self _ (-s),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [show ((x + -s : ℝ) : ℂ) + (u + s) = x + u by push_cast; ring,
    show ((x + -s : ℝ) : ℂ) + (v + s) = x + v by push_cast; ring,
    show 2 * π * I * w * ((x + -s : ℝ) : ℂ) = -2 * π * I * w * s + 2 * π * I * w * x by
      push_cast; ring, exp_add]
  ring

/-! ### An elementary case -/

/-- For parameters that differ by `i b` the quotient of the quantum dilogarithms is elementary. -/
theorem ramanujanIntegral_logistic {b : ℝ} (hb : 0 < b) (w : ℂ) :
    ramanujanIntegral b (b / 2 * I) (-(b / 2 * I)) w =
      ∫ x : ℝ, (1 + exp (2 * π * b * x))⁻¹ * exp (2 * π * I * w * x) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h := (AndersenKashaev.faddeevPhiC_sub_half (b := b) (z := x) (by simpa using hb)).1 (by
    simpa [← ofReal_inv] using hb)
  have h0 : faddeevPhiC b ((x : ℂ) + b / 2 * I) ≠ 0 := by
    rw [AndersenKashaev.faddeevPhiC_ofReal hb]
    refine StateIntegral.faddeevPhi_ne_zero' hb ?_
    have := inv_pos.2 hb
    have hi : ((x : ℂ) + b / 2 * I).im = b / 2 := by simp
    rw [hi, StateIntegral.phiHalfWidth, abs_of_pos (by positivity)]
    linarith
  simp only [← sub_eq_add_neg, h]
  congr 1
  rw [div_mul_cancel_right₀ h0]

/-- **The elementary case of the closed form** is the classical value `-i / (2 b sinh (π w / b))` of
the Fourier integral of `1 / (1 + exp (2 π b x))`. -/
theorem ramanujanValue_logistic {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {w : ℂ} (hw : w.im < 0)
    (hw' : -b < w.im) :
    ramanujanValue b (b / 2 * I) (-(b / 2 * I)) w = -I / (2 * b * sinh (π * w / b)) := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hk : StateIntegral.betaKappa b = (ramanujanConstant b)⁻¹ := by
    rw [StateIntegral.betaKappa_eq hb hb1, ramanujanConstant_ofReal hb.ne', ← exp_neg]
    congr 1
    push_cast
    ring
  have h1 := (AndersenKashaev.faddeevPhiC_sub_half (b := b) (z := w + b / 2 * I)
    (by simpa using hb)).2 (by simp [abs_lt]; constructor <;> linarith)
  have n1 : faddeevPhiC b (w + b / 2 * I + (b : ℂ)⁻¹ / 2 * I) ≠ 0 := by
    rw [AndersenKashaev.faddeevPhiC_ofReal hb]
    refine StateIntegral.faddeevPhi_ne_zero' hb ?_
    have hi : (w + b / 2 * I + (b : ℂ)⁻¹ / 2 * I).im = w.im + b / 2 + b⁻¹ / 2 := by
      simp [← ofReal_inv]
    have := inv_pos.2 hb
    have : b ≤ b⁻¹ := hb1.trans ((one_le_inv₀ hb).2 hb1)
    rw [hi, StateIntegral.phiHalfWidth, abs_lt]
    constructor <;> linarith
  have hΦ : faddeevPhiC b (((b - b⁻¹) / 2 : ℝ) * I) = I * (ramanujanConstant b)⁻¹ / b := by
    rw [AndersenKashaev.faddeevPhiC_ofReal hb, ← hk, StateIntegral.betaKappa]
    generalize faddeevPhi b (((b - b⁻¹) / 2 : ℝ) * I) = P
    field_simp
    linear_combination P * I_sq
  have hE : exp (2 * π * (b : ℂ)⁻¹ * (w + b / 2 * I)) = -exp (π * w / b) ^ 2 := by
    rw [← exp_nat_mul, show 2 * (π : ℂ) * (b : ℂ)⁻¹ * (w + b / 2 * I) =
      (2 : ℕ) * (π * w / b) + π * I by push_cast; field_simp, exp_add, exp_pi_mul_I]
    ring
  rw [ramanujanValue]
  simp only [dilogarithmPole]
  rw [show (b : ℂ) / 2 * I - -(b / 2 * I) - I * (b + (b : ℂ)⁻¹) / 2 =
      (((b - b⁻¹) / 2 : ℝ) : ℂ) * I by push_cast; ring, hΦ,
    show w + I * (b + (b : ℂ)⁻¹) / 2 = w + b / 2 * I + (b : ℂ)⁻¹ / 2 * I by ring,
    show (b : ℂ) / 2 * I - -(b / 2 * I) + w - I * (b + (b : ℂ)⁻¹) / 2 =
      w + b / 2 * I - (b : ℂ)⁻¹ / 2 * I by ring, h1, hE,
    show -2 * (π : ℂ) * I * w * (-(b / 2 * I) + I * (b + (b : ℂ)⁻¹) / 2) = π * w / b by
      field_simp
      linear_combination (-w) * I_sq]
  have n2 : ramanujanConstant b ≠ 0 := exp_ne_zero _
  have n3 := exp_ne_zero (π * w / b)
  rw [sinh, exp_neg]
  generalize exp (π * w / b) = E at n3 ⊢
  generalize faddeevPhiC b (w + b / 2 * I + (b : ℂ)⁻¹ / 2 * I) = P at n1 ⊢
  generalize ramanujanConstant b = Z at n2 ⊢
  by_cases h : 1 - E ^ 2 = 0
  · rw [← sub_eq_add_neg, h, show E - E⁻¹ = -(1 - E ^ 2) / E by field_simp; ring, h]
    simp
  · have h' : E ^ 2 - 1 ≠ 0 := fun h0 => h (by linear_combination -h0)
    rw [show E - E⁻¹ = (E ^ 2 - 1) / E by field_simp, ← sub_eq_add_neg]
    field_simp
    ring

/-- A value: the integral of `exp (πx) / (1 + exp (2πx))` is `1 / 2`. -/
theorem ramanujanValue_one : ramanujanValue 1 (I / 2) (-(I / 2)) (-(I / 2)) = 1 / 2 := by
  have h := ramanujanValue_logistic one_pos le_rfl (w := -(I / 2)) (by simp) (by simp; norm_num)
  rw [ofReal_one, show (1 : ℂ) / 2 * I = I / 2 by ring] at h
  rw [h, show (π : ℂ) * -(I / 2) / 1 = -((π / 2 : ℂ) * I) by ring, sinh_neg, sinh_mul_I,
    sin_pi_div_two]
  field_simp

/-- With equal parameters the closed form is zero: the quotient is `1`, whose Fourier transform
vanishes away from the frequency zero. -/
theorem ramanujanValue_self (u w : ℂ) : ramanujanValue 1 u u w = 0 := by
  have h : faddeevPhiC 1 (-I) = 0 := by
    have h1 : exp (2 * (π : ℂ) * (-I + 2⁻¹ * I)) = -1 := by
      rw [show 2 * (π : ℂ) * (-I + 2⁻¹ * I) = -(π * I) by ring, exp_neg, exp_pi_mul_I]
      norm_num
    norm_num [faddeevPhiC, faddeevPeriod]
    simp [h1]
  rw [ramanujanValue, dilogarithmPole, sub_self, show (0 : ℂ) - I * (1 + 1⁻¹) / 2 = -I by ring, h]
  simp

end Published3.RamanujanIntegralSanity
