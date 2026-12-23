import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.LobachevskyBounds
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ExponentBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.TermBound
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Shift

/-!
# Explicit bounds of single summands of a twist

For `A = a + i y` with `0 < a < 1` a product of the factors `1 - exp (2πi (t + A) / c)` over
`0 < t ≤ m` is `exp (-c Λ / π)` between the half-integral ends and `exp (-π y m / c)`, up to a
factor that is bounded in terms of `A` alone: inside a period by the first order remainder, at
the last factor of a period by the behaviour of Lobachevsky's function at zero, and a whole
period is `1 - exp (2πi A)`.  So a summand of the twist at the deformation `z = x₀ + i v` is at
most the exponential of `c` times the real value, continued with period one, at the point
`(σ + 1/2 + x₀) / c`, up to explicit constants and the values at the starting points.

## Main definitions

* `VolumeConjecture.Expansion.DilogTerm.twistSlack`: the cost of a symbol besides `slack`.
* `VolumeConjecture.Expansion.DilogTerm.twistStart`: the value at its starting point.
* `VolumeConjecture.Expansion.DilogData.twistSlope`: the slope in a residue.
* `VolumeConjecture.ModularityAux.endpointValue`: `Λ (π t / c) c / π - t log c` for large `c`.
* `VolumeConjecture.ModularityAux.cycleLower`, `cycleUpper`: the bounds inside a period.

## Main results

* `VolumeConjecture.ModularityAux.log_norm_twistProduct_mem`: one product.
* `VolumeConjecture.ModularityAux.norm_twistSummand_le`: the summand.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- The finite part `t (1 - log (2π |t|))` of Lobachevsky's function at the scale `1 / c`. -/
def endpointValue (t : ℝ) : ℝ := t * (1 - Real.log (2 * π * |t|))

/-- The defect of the last factor of a period. -/
def lastDefect (a : ℝ) : ℝ :=
  Real.log (2 * π * a) + endpointValue (a + 1 / 2) - endpointValue (a - 1 / 2)

/-- The lower bound inside a period. -/
def cycleLower (A : ℂ) : ℝ :=
  min (-(π / 10)) (Real.log (2 * Real.sin (π * A.re)) - lastDefect A.re - 1 / 100)

/-- The upper bound inside a period. -/
def cycleUpper (A : ℂ) : ℝ :=
  max (π / 10) (Real.log (2 * Real.sin (π * A.re)) - lastDefect A.re + 1 / 100) +
    (Real.log (2 * ‖Complex.sin (π * A)‖) - Real.log (2 * Real.sin (π * A.re)))

end VolumeConjecture.ModularityAux

namespace VolumeConjecture.Expansion

open ModularityAux

/-- The cost of a symbol in a summand of the twist at the argument `A`, besides `slack`: the
whole periods and the two ends. -/
def DilogTerm.twistSlack {n : ℕ} (T : DilogTerm n) (A : ℂ) : ℝ :=
  max ((T.sign : ℝ) * Real.log (2 * ‖Complex.sin (π * A)‖) *
        (if T.offset = T.atN then max ((∑ i, max (T.coeff i) 0 : ℤ) - 1 : ℝ) 0
          else (∑ i, max (T.coeff i) 0 : ℤ)))
      (-((T.sign : ℝ) * Real.log (2 * ‖Complex.sin (π * A)‖) * (∑ i, max (-T.coeff i) 0 : ℤ))) +
    if T.offset = T.atN then max ((T.sign : ℝ) * cycleUpper A) ((T.sign : ℝ) * cycleLower A)
    else |(T.sign : ℝ)| * (cycleUpper A - cycleLower A)

/-- The value at the starting point of a symbol in a summand of the twist at the deformation of
`x₀`. -/
def DilogTerm.twistStart {n : ℕ} (T : DilogTerm n) (x₀ : Fin n → ℝ) (c : ℕ) : ℝ :=
  c * ((T.sign : ℝ) *
    (lobachevsky (π * (((T.offset - T.atN : ℤ) + 1 / 2 + T.realArg x₀) / c)) / π))

/-- The slope of the logarithm of the modulus of a twist summand in the residue `i`, times `c`. -/
def DilogData.twistSlope {n : ℕ} (D : DilogData n) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(2 * π * ∑ l, ((D.quad i l : ℝ) + D.quad l i) * v l) -
    π * ∑ j, ((D.term j).sign : ℝ) * (D.term j).dir v * (D.term j).coeff i

end VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- The sine of a point is at least that of its real part. -/
theorem abs_sin_re_le_norm_sin (u : ℂ) : |Real.sin u.re| ≤ ‖Complex.sin u‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  conv_rhs => rw [← re_add_im u, sin_add_mul_I]
  rw [← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh, add_re, mul_re, ofReal_re,
    ofReal_im, ofReal_re, ofReal_im]
  simp only [mul_re, I_re, mul_zero, ofReal_im, mul_im, I_im, zero_mul, sub_zero, add_zero,
    sub_self, mul_one]
  rw [abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) 
    (by rw [abs_of_pos (Real.cosh_pos _)]; exact Real.one_le_cosh _)

variable {c : ℕ}

/-- A factor of the twist. -/
theorem norm_one_sub_exp_mul_zpow (A : ℂ) (i : ℤ) :
    ‖1 - exp (2 * π * I * A / c) * root c ^ i‖ * Real.exp (π * (A.im / c)) =
      2 * ‖Complex.sin (π * ((i + A) / c))‖ := by
  rw [root, ← exp_int_mul, ← exp_add,
    show 2 * π * I * A / c + i * (2 * π * I / c) = 2 * π * I * ((i + A) / c) by ring,
    norm_one_sub_exp_two_pi]
  rw [show ((((i : ℤ) : ℂ) + A) / c).im = A.im / c by simp [Complex.div_natCast_im],
    mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The factor at the real part is smaller. -/
theorem norm_one_sub_exp_re_mul_zpow_le (A : ℂ) (i : ℤ) :
    ‖1 - exp (2 * π * I * (A.re : ℂ) / c) * root c ^ i‖ ≤
      ‖1 - exp (2 * π * I * A / c) * root c ^ i‖ * Real.exp (π * (A.im / c)) := by
  have h := norm_one_sub_exp_mul_zpow (c := c) (A.re : ℂ) i
  rw [ofReal_im, zero_div, mul_zero, Real.exp_zero, mul_one] at h
  rw [h, norm_one_sub_exp_mul_zpow]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [show (π : ℂ) * ((i + (A.re : ℂ)) / c) = ((π * ((i + A.re) / c) : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_sin, norm_real, Real.norm_eq_abs]
  refine le_trans (le_of_eq (congrArg (fun t => |Real.sin t|) ?_)) (abs_sin_re_le_norm_sin _)
  simp [Complex.div_natCast_re]

/-- Lobachevsky's function at the scale `1 / c`. -/
theorem abs_mul_lobachevsky_div_sub_le (hc : 32 ≤ c) {t : ℝ} (ht : |t| ≤ 3 / 2) :
    |c * (lobachevsky (π * (t / c)) / π) - (endpointValue t + t * Real.log c)| ≤ 3 / 1000 := by
  have hc' : (32 : ℝ) ≤ c := by exact_mod_cast hc
  have hπ := Real.pi_pos
  have key : ∀ s : ℝ, 0 < s → s ≤ 3 / 2 →
      |c * (lobachevsky (π * (s / c)) / π) - (endpointValue s + s * Real.log c)| ≤ 3 / 1000 := by
    intro s hs hs'
    set θ := π * (s / c) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 3 / 20 := by
      rw [hθ, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_lt_d2]
    have hlo := Canon.le_lobachevsky hθ0 (by linarith [Real.pi_gt_three])
    have hhi := Canon.lobachevsky_le hθ0 (by linarith [Real.pi_gt_three])
    have hlog : Real.log (2 * θ) = Real.log (2 * π * |s|) - Real.log c := by
      rw [← Real.log_div (by positivity) (by linarith), abs_of_pos hs, hθ]
      ring_nf
    have e : c * (lobachevsky θ / π) - (endpointValue s + s * Real.log c) =
        c / π * (lobachevsky θ - θ * (1 - Real.log (2 * θ))) := by
      rw [endpointValue, hlog, hθ]; field_simp; ring
    have h5 : θ ^ 5 / 700 ≤ θ ^ 3 / 700 := div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one hθ0.le (by linarith) (by norm_num)) (by norm_num)
    have hsmall : c / π * (θ ^ 3 / 18 + θ ^ 3 / 700) ≤ 3 / 1000 := by
      have e' : c / π * (θ ^ 3 / 18 + θ ^ 3 / 700) =
          π ^ 2 * s ^ 3 / c ^ 2 * (1 / 18 + 1 / 700) := by
        rw [hθ]; field_simp
      rw [e']
      have : π ^ 2 * s ^ 3 / c ^ 2 ≤ (315 / 100) ^ 2 * (3 / 2) ^ 3 / 32 ^ 2 := by
        gcongr
        linarith [Real.pi_lt_d2]
      linarith
    rw [e, abs_of_nonneg (mul_nonneg (by positivity) (by linarith [pow_pos hθ0 3]))]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsmall
  rcases lt_trichotomy t 0 with h | rfl | h
  · have := key (-t) (by linarith) (by linarith [neg_abs_le t])
    rw [neg_div, mul_neg, lobachevsky_neg, endpointValue, abs_neg] at this
    rw [← abs_neg, endpointValue]
    convert this using 2
    ring
  · norm_num [endpointValue, lobachevsky]
  · exact key t h ((le_abs_self t).trans ht)

variable {A : ℂ}

/-- A point `a ∈ (0, 1)` is no zero of a factor. -/
theorem exp_pow_ne_one (hc : 0 < c) (h0 : 0 < A.re) (h1 : A.re < 1) :
    exp (2 * π * I * A / c) ^ c ≠ 1 := by
  rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc.ne')]
  intro h
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  have hA : A = k := mul_left_cancel₀ two_pi_I_ne_zero (hk.trans (mul_comm _ _))
  rw [hA, intCast_re] at h0 h1
  have : (0 : ℤ) < k := Int.cast_pos.1 h0
  have : k < 1 := by exact_mod_cast h1
  omega

/-- The whole period. -/
theorem prod_norm_one_sub_period (hc : 0 < c) (A : ℂ) :
    ∏ t ∈ range c, ‖1 - exp (2 * π * I * A / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖ *
      Real.exp (π * (A.im / c)) = 2 * ‖Complex.sin (π * A)‖ := by
  simp only [zpow_natCast]
  rw [prod_mul_distrib, prod_const, card_range, ← norm_prod,
    prod_one_sub_mul_pow (isPrimitiveRoot_root hc.ne') hc, ← Real.exp_nat_mul, ← exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc.ne'), norm_one_sub_exp_two_pi, mul_assoc,
    ← Real.exp_add, show -(π * A.im) + (c : ℝ) * (π * (A.im / c)) = 0 by field_simp; ring,
    Real.exp_zero, mul_one]

/-- Inside a period a product is a quotient of exponentials of Faddeev's dilogarithm. -/
theorem twistProduct_eq_exp_qdilog (hc : 0 < c) (h0 : 0 < A.re) (h1 : A.re < 1) {m : ℕ}
    (hm : m + 2 ≤ c) :
    twistProduct (root c) (exp (2 * π * I * A / c)) 0 (m : ℤ) =
      exp (qdilog c ((1 / 2 + A) / c) - qdilog c ((m + 1 / 2 + A) / c)) := by
  induction m with
  | zero => simp [twistProduct_zero]
  | succ k ih =>
    have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
    have hk : (k : ℝ) + 3 ≤ c := by exact_mod_cast (show k + 3 ≤ c by omega)
    have hne := one_sub_mul_zpow_ne_zero (isPrimitiveRoot_root hc.ne') (exp_pow_ne_one hc h0 h1)
      (0 + (k : ℤ) + 1)
    have h := qdilog_sub hc (t := ((k : ℂ) + 1 + A) / c)
      (by
        simp only [div_natCast_re, add_re, natCast_re, one_re]
        rw [div_lt_div_iff₀ (by positivity) hcR]
        nlinarith [k.cast_nonneg (α := ℝ)])
      (by
        simp only [div_natCast_re, add_re, natCast_re, one_re]
        rw [lt_sub_iff_add_lt, show ((k : ℝ) + 1 + A.re) / c + 1 / (2 * c) =
          ((k : ℝ) + 1 + A.re + 1 / 2) / c by field_simp, div_lt_one hcR]
        linarith)
    rw [show ((k : ℂ) + 1 + A) / c - 1 / (2 * c) = ((k : ℂ) + 1 / 2 + A) / c by field_simp; ring,
      show ((k : ℂ) + 1 + A) / c + 1 / (2 * c) = (((k + 1 : ℕ) : ℂ) + 1 / 2 + A) / c by
        push_cast; field_simp; ring] at h
    rw [show (2 : ℂ) * π * I * (((k : ℂ) + 1 + A) / c) =
        2 * π * I * A / c + (0 + (k : ℤ) + 1 : ℤ) * (2 * π * I / c) by push_cast; ring,
      exp_add, exp_int_mul] at h
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
      twistProduct_add_one (isPrimitiveRoot_root hc.ne') (exp_pow_ne_one hc h0 h1),
      ih (by omega)]
    conv_lhs => arg 2; rw [← exp_log hne]
    rw [← exp_add, root, ← h]
    congr 1
    ring

/-- The real factors inside a period. -/
theorem abs_log_prod_real_le (hc : 32 ≤ c) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {m : ℕ}
    (hm : m + 2 ≤ c) :
    |Real.log (∏ t ∈ range m, ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖) +
        c * (lobachevsky (π * ((m + 1 / 2 + a) / c)) / π -
          lobachevsky (π * ((1 / 2 + a) / c)) / π)| ≤ π / 10 := by
  have hc0 : 0 < c := by omega
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc0
  have hm' : (m : ℝ) + 2 ≤ c := by exact_mod_cast hm
  have hval : Real.log (∏ t ∈ range m,
      ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖) =
      (qdilog c (((1 / 2 + a) / c : ℝ) : ℂ)).re -
        (qdilog c (((m + 1 / 2 + a) / c : ℝ) : ℂ)).re := by
    have h := congrArg norm
      (twistProduct_eq_exp_qdilog (A := (a : ℂ)) hc0 (by simpa using h0) (by simpa using h1) hm)
    rw [twistProduct, Int.toNat_natCast, show (-(m : ℤ)).toNat = 0 by omega, prod_range_zero,
      div_one, norm_prod, norm_exp, sub_re] at h
    rw [show ∏ t ∈ range m, ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖ =
        ∏ t ∈ range m, ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((0 : ℤ) + 1 + (t : ℤ))‖ from
      prod_congr rfl fun t _ => by push_cast; ring_nf, h, Real.log_exp]
    push_cast
    ring_nf
  rw [hval]
  have e : ∀ x : ℝ, 0 ≤ x → x + 2 ≤ c →
      |(qdilog c (((x + 1 / 2 + a) / c : ℝ) : ℂ)).re -
        c * (lobachevsky (π * ((x + 1 / 2 + a) / c)) / π)| ≤ π / 20 := fun x hx hx' => by
    refine abs_re_qdilog_sub_lobachevsky_le hc ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) hcR]; nlinarith
    · rw [le_sub_iff_add_le, show (x + 1 / 2 + a) / c + 1 / (2 * c) = (x + 1 + a) / (c : ℝ) by
        field_simp; ring, div_le_one hcR]
      linarith
  have h2 := abs_le.1 (e m (Nat.cast_nonneg m) hm')
  have h3 := abs_le.1 (e 0 le_rfl (by linarith))
  rw [zero_add] at h3
  rw [abs_le]
  constructor <;> linarith

/-- The real factors of a period but the last. -/
theorem abs_log_prod_real_last_le (hc : 32 ≤ c) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {m : ℕ}
    (hm : m + 1 = c) :
    |Real.log (∏ t ∈ range m, ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖) +
        c * (lobachevsky (π * ((m + 1 / 2 + a) / c)) / π -
          lobachevsky (π * ((1 / 2 + a) / c)) / π) -
        (Real.log (2 * Real.sin (π * a)) - lastDefect a)| ≤ 1 / 100 := by
  have hc0 : 0 < c := by omega
  have hc' : (32 : ℝ) ≤ c := by exact_mod_cast hc
  have hπ := Real.pi_pos
  have hmc : (m : ℝ) + 1 = c := by exact_mod_cast hm
  have hper := prod_norm_one_sub_period hc0 (a : ℂ)
  simp only [ofReal_im, zero_div, mul_zero, Real.exp_zero, mul_one] at hper
  rw [show (π : ℂ) * (a : ℂ) = ((π * a : ℝ) : ℂ) by push_cast; rfl, ← ofReal_sin, norm_real,
    Real.norm_eq_abs, ← hm, prod_range_succ, hm] at hper
  have hsin : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  rw [abs_of_pos hsin] at hper
  have hlast : ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((c : ℕ) : ℤ)‖ =
      2 * Real.sin (π * (a / c)) := by
    rw [zpow_natCast, (isPrimitiveRoot_root hc0.ne').pow_eq_one, mul_one,
      show 2 * π * I * (a : ℂ) / c = 2 * π * I * ((a / c : ℝ) : ℂ) by push_cast; ring,
      norm_one_sub_exp_two_pi, ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one,
      show (π : ℂ) * ((a / c : ℝ) : ℂ) = ((π * (a / c) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_sin,
      norm_real, Real.norm_eq_abs, abs_of_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_right hπ ((div_lt_one (by linarith)).2 (by linarith)))
  rw [hlast] at hper
  set θ := π * (a / c) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 10 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_lt_d2]
  have hlower : θ * (1 - 1 / 400) ≤ Real.sin θ := by
    nlinarith [Real.sin_gt_sub_cube hθ0, mul_le_mul_of_nonneg_left
      (mul_self_le_mul_self hθ0.le hθ1) hθ0.le]
  have hsθ : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hlower
  have hgc : |Real.log (2 * Real.sin θ) - (Real.log (2 * π * a) - Real.log c)| ≤ 3 / 1000 := by
    rw [← Real.log_div (by positivity) (by linarith), show 2 * π * a / c = 2 * θ by rw [hθ]; ring,
      ← Real.log_div (by positivity) (by positivity), mul_div_mul_left _ _ two_ne_zero, abs_le]
    have hr : 1 - 1 / 400 ≤ Real.sin θ / θ := by rw [le_div_iff₀ hθ0]; linarith
    have hr0 : 0 < Real.sin θ / θ := by linarith
    constructor
    · have hi := Real.one_sub_inv_le_log_of_pos hr0
      have : (Real.sin θ / θ)⁻¹ ≤ 1 + 3 / 1000 := by
        rw [inv_le_iff_one_le_mul₀ hr0]; nlinarith
      linarith
    · exact (Real.log_nonpos hr0.le ((div_le_one hθ0).2 (Real.sin_le hθ0.le))).trans (by norm_num)
  have hval : Real.log (∏ t ∈ range m,
      ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖) =
      Real.log (2 * Real.sin (π * a)) - Real.log (2 * Real.sin θ) := by
    have hne : (∏ t ∈ range m,
        ‖1 - exp (2 * π * I * (a : ℂ) / c) * root c ^ ((t + 1 : ℕ) : ℤ)‖) ≠ 0 := fun h => by
      rw [h, zero_mul] at hper; linarith
    rw [← hper, Real.log_mul hne (by positivity)]
    ring
  have hshift : lobachevsky (π * ((m + 1 / 2 + a) / c)) = lobachevsky (π * ((a - 1 / 2) / c)) := by
    rw [show π * ((m + 1 / 2 + a) / c) = π * ((a - 1 / 2) / c) + π by
      rw [← hmc]; field_simp; ring]
    exact lobachevsky_add_pi _
  have p1 := abs_le.1 (abs_mul_lobachevsky_div_sub_le hc (t := a - 1 / 2)
    (abs_le.2 ⟨by linarith, by linarith⟩))
  have p2 := abs_le.1 (abs_mul_lobachevsky_div_sub_le hc (t := a + 1 / 2)
    (abs_le.2 ⟨by linarith, by linarith⟩))
  rw [hval, hshift, add_comm (1 / 2 : ℝ) a, lastDefect, abs_le]
  have := abs_le.1 hgc
  constructor <;> linarith

/-- **One product of the twist**, up to whole periods. -/
theorem log_norm_twistProduct_mem (hc : 32 ≤ c) (h0 : 0 < A.re) (h1 : A.re < 1) (m : ℤ) :
    Real.log ‖twistProduct (root c) (exp (2 * π * I * A / c)) 0 m‖ +
        c * (lobachevsky (π * ((m + 1 / 2 + A.re) / c)) / π -
          lobachevsky (π * ((1 / 2 + A.re) / c)) / π) + π * A.im * m / c -
        (m / (c : ℤ) : ℤ) * Real.log (2 * ‖Complex.sin (π * A)‖) ∈
      Set.Icc (cycleLower A) (cycleUpper A) := by
  have hc0 : 0 < c := by omega
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc0
  set ζ := root c with hζdef
  set w := exp (2 * π * I * A / c) with hwdef
  set w' := exp (2 * π * I * (A.re : ℂ) / c) with hw'def
  have hζ : IsPrimitiveRoot ζ c := isPrimitiveRoot_root hc0.ne'
  have hw : w ^ c ≠ 1 := exp_pow_ne_one hc0 h0 h1
  have hw' : w' ^ c ≠ 1 := exp_pow_ne_one hc0 (by simpa using h0) (by simpa using h1)
  set e := Real.exp (π * (A.im / c)) with he
  set U : ℕ → ℝ := fun t => ‖1 - w * ζ ^ ((t + 1 : ℕ) : ℤ)‖ * e
  set V : ℕ → ℝ := fun t => ‖1 - w' * ζ ^ ((t + 1 : ℕ) : ℤ)‖
  have hU : ∀ t, 0 < U t := fun t =>
    mul_pos (norm_pos_iff.2 (one_sub_mul_zpow_ne_zero hζ hw _)) (Real.exp_pos _)
  have hV : ∀ t, 0 < V t := fun t => norm_pos_iff.2 (one_sub_mul_zpow_ne_zero hζ hw' _)
  have hVU : ∀ t, V t ≤ U t := fun t => norm_one_sub_exp_re_mul_zpow_le A _
  set r := (m % (c : ℤ)).toNat with hr
  have hrz : (r : ℤ) = m % c :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hc0.ne'))
  have hrc : r < c := by
    have := Int.emod_lt_of_pos m (Int.natCast_pos.2 hc0); omega
  set q := m / (c : ℤ) with hq
  have hm : m = (c : ℤ) * q + r := by rw [hrz, hq, Int.mul_ediv_add_emod]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hc0.ne'
  have hsA : 0 < Real.sin (π * A.re) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hUc : ∏ t ∈ range c, U t = 2 * ‖Complex.sin (π * A)‖ := prod_norm_one_sub_period hc0 A
  have hVc : ∏ t ∈ range c, V t = 2 * Real.sin (π * A.re) := by
    have h := prod_norm_one_sub_period hc0 (A.re : ℂ)
    simp only [ofReal_im, zero_div, mul_zero, Real.exp_zero, mul_one] at h
    rw [h, show (π : ℂ) * (A.re : ℂ) = ((π * A.re : ℝ) : ℂ) by push_cast; rfl, ← ofReal_sin,
      norm_real, Real.norm_eq_abs, abs_of_pos hsA]
  have hsCA : 0 < 2 * ‖Complex.sin (π * A)‖ := hUc ▸ prod_pos fun t _ => hU t
  -- the product
  have hP : Real.log ‖twistProduct ζ w 0 m‖ =
      q * (Real.log (2 * ‖Complex.sin (π * A)‖) - π * A.im) +
        (Real.log (∏ t ∈ range r, U t) - r * (π * (A.im / c))) := by
    rw [hm, twistProduct_add hζ hw, zero_add, twistProduct_mul_order hζ hc0 hw, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 (zpow_ne_zero _ (sub_ne_zero.2 hw.symm)))
        (norm_ne_zero_iff.2 (twistProduct_ne_zero hζ hw _ _)), norm_zpow, Real.log_zpow]
    have hone : Real.log ‖1 - w ^ c‖ = Real.log (2 * ‖Complex.sin (π * A)‖) - π * A.im := by
      rw [hwdef, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc0.ne'),
        norm_one_sub_exp_two_pi, Real.log_mul hsCA.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hrun : ‖twistProduct ζ w ((c : ℤ) * q) (r : ℤ)‖ =
        ∏ t ∈ range r, ‖1 - w * ζ ^ ((t + 1 : ℕ) : ℤ)‖ := by
      have h := twistProduct_mul_zpow (w := w) hζ0 0 ((c : ℤ) * q) (r : ℤ)
      rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one, zero_add] at h
      rw [← h, twistProduct, Int.toNat_natCast, show (-(r : ℤ)).toNat = 0 by omega,
        prod_range_zero, div_one, norm_prod]
      exact prod_congr rfl fun t _ => by push_cast; ring_nf
    rw [hone, hrun]
    congr 1
    simp only [U, prod_mul_distrib, prod_const, card_range]
    rw [Real.log_mul (prod_pos fun t _ => norm_pos_iff.2 (one_sub_mul_zpow_ne_zero hζ hw _)).ne'
      (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp]
    ring
  -- the complex part lies between the real one and its surplus of a period
  have hlow : Real.log (∏ t ∈ range r, V t) ≤ Real.log (∏ t ∈ range r, U t) :=
    Real.log_le_log (prod_pos fun t _ => hV t)
      (prod_le_prod (fun t _ => (hV t).le) fun t _ => hVU t)
  have hhigh : Real.log (∏ t ∈ range r, U t) - Real.log (∏ t ∈ range r, V t) ≤
      Real.log (2 * ‖Complex.sin (π * A)‖) - Real.log (2 * Real.sin (π * A.re)) := by
    rw [← hUc, ← hVc, ← prod_range_mul_prod_Ico U hrc.le, ← prod_range_mul_prod_Ico V hrc.le,
      Real.log_mul (prod_pos fun t _ => hU t).ne' (prod_pos fun t _ => hU t).ne',
      Real.log_mul (prod_pos fun t _ => hV t).ne' (prod_pos fun t _ => hV t).ne']
    have := Real.log_le_log (prod_pos fun t _ => hV t)
      (prod_le_prod (s := Finset.Ico r c) (fun t _ => (hV t).le) fun t _ => hVU t)
    linarith
  -- Lobachevsky's function has period one
  have hper : lobachevsky (π * ((m + 1 / 2 + A.re) / c)) =
      lobachevsky (π * ((r + 1 / 2 + A.re) / c)) := by
    rw [show π * (((m : ℤ) + 1 / 2 + A.re) / c) = π * ((r + 1 / 2 + A.re) / c) + q * π by
      rw [hm]; push_cast; field_simp; ring]
    exact (show Function.Periodic lobachevsky π from lobachevsky_add_pi).int_mul q _
  have hlin : π * A.im * m / c = q * (π * A.im) + r * (π * (A.im / c)) := by
    rw [hm]; push_cast; field_simp
  rw [hP, hper, hlin, Set.mem_Icc, cycleLower, cycleUpper]
  rcases Nat.lt_or_ge (r + 1) c with hr1 | hr1
  · have h := abs_le.1 (abs_log_prod_real_le hc h0 h1 (m := r) (by omega))
    constructor
    · refine (min_le_left _ _).trans ?_
      linarith
    · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
      linarith
  · have h := abs_le.1 (abs_log_prod_real_last_le hc h0 h1 (m := r) (by omega))
    constructor
    · refine (min_le_right _ _).trans ?_
      linarith
    · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      linarith

variable {n : ℕ} {D : DilogData n}

/-- The deformation of a symbol. -/
theorem prod_exp_coordinates (T : DilogTerm n) (c : ℕ) (z : Fin n → ℂ) :
    ∏ i, exp (2 * π * I * z i / c) ^ T.coeff i =
      exp (2 * π * I * T.arg z / c) * root c ^ (-T.atN) := by
  rw [root, DilogTerm.arg, ← exp_int_mul, ← exp_add]
  simp only [← exp_int_mul, ← exp_sum]
  congr 1
  simp only [mul_add, add_div, mul_sum, sum_div]
  push_cast
  rw [add_assoc, show 2 * π * I * (T.atN : ℂ) / c + -(T.atN : ℂ) * (2 * π * I / c) = 0 by ring,
    add_zero]
  exact sum_congr rfl fun i _ => by ring

/-- **One symbol of a summand of the twist.** -/
theorem sign_mul_log_norm_twistProduct_le (T : DilogTerm n) (hc : 32 ≤ c) {x₀ v : Fin n → ℝ}
    (h0 : 0 < T.realArg x₀) (h1 : T.realArg x₀ < 1) {σ : Fin n → ℤ}
    (hσ : ∀ i, σ i ∈ Finset.Ico (0 : ℤ) c) :
    (T.sign : ℝ) * Real.log ‖twistProduct (root c)
        (∏ i, exp (2 * π * I * complexPoint x₀ v i / c) ^ T.coeff i) T.offset
        (∑ i, T.coeff i * σ i)‖ ≤
      -(c * ((T.sign : ℝ) * (lobachevsky (π * (((∑ i, T.coeff i * σ i + T.offset - T.atN : ℤ) +
          1 / 2 + T.realArg x₀) / c)) / π))) +
        c * ((T.sign : ℝ) * (lobachevsky (π * (((T.offset - T.atN : ℤ) +
          1 / 2 + T.realArg x₀) / c)) / π)) +
        T.twistSlack (T.arg (complexPoint x₀ v)) -
        π * ((T.sign : ℝ) * T.dir v * (∑ i, T.coeff i * σ i : ℤ)) / c := by
  have hc0 : 0 < c := by omega
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc0
  have hA : T.arg (complexPoint x₀ v) = T.realArg x₀ + T.dir v * I := T.arg_complexPoint x₀ v
  set A := T.arg (complexPoint x₀ v) with hAdef
  have hre : A.re = T.realArg x₀ := by rw [hA]; simp
  have him : A.im = T.dir v := by rw [hA]; simp
  set ζ := root c with hζdef
  have hζ : IsPrimitiveRoot ζ c := isPrimitiveRoot_root hc0.ne'
  have hw : exp (2 * π * I * A / c) ^ c ≠ 1 := exp_pow_ne_one hc0 (hre ▸ h0) (hre ▸ h1)
  set o := T.offset - T.atN with ho
  set ρ := ∑ i, T.coeff i * σ i with hρ
  have hprod : ∏ i, exp (2 * π * I * complexPoint x₀ v i / c) ^ T.coeff i =
      exp (2 * π * I * A / c) * ζ ^ (-T.atN) := prod_exp_coordinates T c (complexPoint x₀ v)
  rw [hprod, twistProduct_mul_zpow (hζ.ne_zero hc0.ne'), ← sub_eq_add_neg, ← ho]
  have hsplit : Real.log ‖twistProduct ζ (exp (2 * π * I * A / c)) o ρ‖ =
      Real.log ‖twistProduct ζ (exp (2 * π * I * A / c)) 0 (o + ρ)‖ -
        Real.log ‖twistProduct ζ (exp (2 * π * I * A / c)) 0 o‖ := by
    rw [twistProduct_add hζ hw 0 o ρ, zero_add, norm_mul, Real.log_mul
      (norm_ne_zero_iff.2 (twistProduct_ne_zero hζ hw _ _))
      (norm_ne_zero_iff.2 (twistProduct_ne_zero hζ hw _ _))]
    ring
  have hend := log_norm_twistProduct_mem hc (hre ▸ h0) (hre ▸ h1) (o + ρ)
  have hstart := log_norm_twistProduct_mem hc (hre ▸ h0) (hre ▸ h1) o
  rw [hre, him, Set.mem_Icc, ← hζdef] at hend hstart
  set ε : ℝ := (T.sign : ℝ)
  set L := Real.log (2 * ‖Complex.sin (π * A)‖)
  set q := (o + ρ) / (c : ℤ)
  set q' := o / (c : ℤ)
  -- the whole periods
  set P : ℤ := ∑ i, max (T.coeff i) 0 with hP
  set Q : ℤ := ∑ i, max (-T.coeff i) 0 with hQ
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => le_max_right _ _
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => le_max_right _ _
  have hρ1 : ρ ≤ P * ((c : ℤ) - 1) ∧ -(Q * ((c : ℤ) - 1)) ≤ ρ := by
    rw [hρ, hP, hQ, sum_mul, sum_mul, ← sum_neg_distrib]
    refine ⟨sum_le_sum fun i _ => ?_, sum_le_sum fun i _ => ?_⟩ <;>
    · obtain ⟨s0, s1⟩ := Finset.mem_Ico.1 (hσ i)
      nlinarith [le_max_left (T.coeff i) 0, le_max_right (T.coeff i) 0,
        le_max_left (-T.coeff i) 0, le_max_right (-T.coeff i) 0]
  have hcz : (0 : ℤ) < c := Int.natCast_pos.2 hc0
  have ho1 := Int.mul_ediv_add_emod o c
  have ho2 := Int.emod_nonneg o hcz.ne'
  have ho3 := Int.emod_lt_of_pos o hcz
  have hq1 : -Q ≤ q - q' := by
    have : q' - Q ≤ q := (Int.le_ediv_iff_mul_le hcz).2 (by nlinarith [hρ1.2])
    linarith
  set up : ℝ := if T.offset = T.atN then max ((P : ℝ) - 1) 0 else (P : ℝ) with hup
  have hq2 : ((q - q' : ℤ) : ℝ) ≤ up := by
    rw [hup]
    split_ifs with h
    · have ho0 : o = 0 := by rw [ho, h, sub_self]
      rcases hP0.lt_or_eq with hp | hp
      · refine le_trans ?_ (le_max_left _ _)
        have : q < P := (Int.ediv_lt_iff_lt_mul hcz).2 (by nlinarith [hρ1.1])
        have : q - q' ≤ P - 1 := by simp only [q', ho0, Int.zero_ediv]; linarith
        exact_mod_cast this
      · refine le_trans ?_ (le_max_right _ _)
        have : q ≤ 0 := by
          have : q < 1 := (Int.ediv_lt_iff_lt_mul hcz).2 (by rw [← hp] at hρ1; linarith [hρ1.1])
          omega
        have : q - q' ≤ 0 := by simp only [q', ho0, Int.zero_ediv]; linarith
        exact_mod_cast this
    · have : q < q' + P + 1 := (Int.ediv_lt_iff_lt_mul hcz).2 (by nlinarith [hρ1.1])
      exact_mod_cast (show q - q' ≤ P by omega)
  have hperiod : ε * ((q : ℝ) - q') * L ≤ max (ε * L * up) (-(ε * L * (Q : ℝ))) := by
    have h1' : -(Q : ℝ) ≤ (q : ℝ) - q' := by exact_mod_cast hq1
    have h2' : (q : ℝ) - q' ≤ up := by exact_mod_cast hq2
    rcases le_total 0 (ε * L) with h | h
    · refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left h2' h]
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [mul_le_mul_of_nonpos_left h1' h]
  have hwidth : ∀ X Y : ℝ, cycleLower A ≤ X → X ≤ cycleUpper A →
      cycleLower A ≤ Y → Y ≤ cycleUpper A → (T.offset = T.atN → Y = 0) →
      ε * (X - Y) ≤ if T.offset = T.atN then max (ε * cycleUpper A) (ε * cycleLower A)
        else |ε| * (cycleUpper A - cycleLower A) := by
    intro X Y hX hX' hY hY' hY0
    split_ifs with h
    · rw [hY0 h, sub_zero]
      rcases le_total 0 ε with hε | hε
      · exact (mul_le_mul_of_nonneg_left hX' hε).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_left hX hε).trans (le_max_right _ _)
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hw0 := hwidth _ _ hend.1 hend.2 hstart.1 hstart.2 (fun h => by
    have ho0 : o = 0 := by rw [ho, h, sub_self]
    simp [q', ho0, twistProduct_zero])
  rw [hsplit, DilogTerm.twistSlack, ← hP, ← hQ, ← hup,
    show ρ + T.offset - T.atN = o + ρ by rw [ho]; ring]
  set Φ : ℤ → ℝ := fun m => lobachevsky (π * (((m : ℝ) + 1 / 2 + T.realArg x₀) / c)) / π
  set K := Real.log ‖twistProduct ζ (exp (2 * π * I * A / c)) 0 (o + ρ)‖
  set K' := Real.log ‖twistProduct ζ (exp (2 * π * I * A / c)) 0 o‖
  set Λ₀ := lobachevsky (π * ((1 / 2 + T.realArg x₀) / c)) / π
  have e2 : ε * ((K + c * (Φ (o + ρ) - Λ₀) + π * T.dir v * ((o + ρ : ℤ) : ℝ) / c - q * L) -
      (K' + c * (Φ o - Λ₀) + π * T.dir v * (o : ℝ) / c - q' * L)) =
      ε * (K - K') + c * (ε * Φ (o + ρ)) - c * (ε * Φ o) +
        π * (ε * T.dir v * (ρ : ℝ)) / c - ε * ((q : ℝ) - q') * L := by
    push_cast
    ring
  simp only [Φ] at e2 ⊢
  linarith

/-- The real value has period one in every coordinate. -/
theorem realValue_fract (x : Fin n → ℝ) :
    D.realValue (fun i => Int.fract (x i)) = D.realValue x := by
  refine congrArg Neg.neg (sum_congr rfl fun j _ => ?_)
  rw [show π * (D.term j).realArg x = π * (D.term j).realArg (fun i => Int.fract (x i)) +
      ((∑ i, (D.term j).coeff i * ⌊x i⌋ : ℤ) : ℝ) * π by
    simp only [DilogTerm.realArg, Int.fract, mul_sub, sum_sub_distrib]
    push_cast
    ring]
  rw [(show Function.Periodic lobachevsky π from lobachevsky_add_pi).int_mul _ _]

/-- **A summand of the twist** at `exp (2πi / c)` and the deformation of `x₀ + i v` is at most the
exponential of `c` times the real value at the point `(σ + 1/2 + x₀) / c`, taken modulo one, and
explicit costs. -/
theorem norm_twistSummand_le (hD : HasRootPhase D) (hc : 32 ≤ c) {x₀ v : Fin n → ℝ}
    (hx : ∀ j, (D.term j).realArg x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hshift : ∀ j, |(D.term j).shift.re| ≤ c) {σ : Fin n → ℤ}
    (hσ : ∀ i, σ i ∈ Finset.Ico (0 : ℤ) c) :
    ‖twistSummand D (root c) (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) σ‖ ≤
      Real.exp (c * D.realValue (fun i => Int.fract (((σ i : ℝ) + 1 / 2 + x₀ i) / c)) +
        ∑ j, ((D.term j).slack c + (D.term j).twistSlack ((D.term j).arg (complexPoint x₀ v)) +
          (D.term j).twistStart x₀ c) +
        ∑ i, max 0 (D.twistSlope v i)) := by
  have hc0 : 0 < c := by omega
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc0
  have hζ : IsPrimitiveRoot (root c) c := isPrimitiveRoot_root hc0.ne'
  set x' : Fin n → ℝ := fun i => ((σ i : ℝ) + 1 / 2 + x₀ i) / c with hx'
  rw [realValue_fract]
  have hθ : ∀ i : Fin n, ‖exp (2 * π * I * complexPoint x₀ v i / c) ^ slopeExponent D σ i‖ =
      Real.exp (-(2 * π * v i * (slopeExponent D σ i : ℤ)) / c) := fun i => by
    rw [norm_zpow, norm_exp, ← Real.rpow_intCast, ← Real.exp_mul]
    congr 1
    simp [Complex.div_natCast_re, complexPoint_apply]
    ring
  set P := fun j => twistProduct (root c)
    (∏ i, exp (2 * π * I * complexPoint x₀ v i / c) ^ (D.term j).coeff i) (D.term j).offset
    (∑ i, (D.term j).coeff i * σ i)
  have hP : ∀ j, 0 < ‖P j‖ := fun j => norm_pos_iff.2 (twistProduct_ne_zero hζ (fun h => by
    have hne := exp_pow_ne_one (A := (D.term j).arg (complexPoint x₀ v)) hc0
      (by rw [DilogTerm.arg_complexPoint]; simpa using (hx j).1)
      (by rw [DilogTerm.arg_complexPoint]; simpa using (hx j).2)
    refine hne ?_
    rwa [prod_exp_coordinates, mul_pow, ← zpow_natCast (root c ^ _), ← zpow_mul, mul_comm (-_),
      zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one] at h) _ _)
  rw [twistSummand, norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_neg, norm_one,
    hζ.norm'_eq_one hc0.ne', one_zpow, one_zpow, one_mul, one_mul, norm_prod, norm_prod,
    prod_congr rfl (fun i _ => hθ i), ← Real.exp_sum,
    prod_congr rfl (fun j _ => (norm_zpow (P j) (D.term j).sign).trans (by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (hP j)])), ← Real.exp_sum, ← Real.exp_add,
    Real.exp_le_exp]
  have hslope : ∀ i, (slopeExponent D σ i : ℝ) = ∑ l, ((D.quad i l : ℝ) + D.quad l i) * σ l :=
    fun i => by
      have h := congrArg (fun r : ℚ => (r : ℝ)) (slopeExponent_cast hD σ i)
      push_cast at h
      exact h
  have hterm : ∀ j, Real.log ‖P j‖ * ((D.term j).sign : ℝ) ≤
      -(c * (((D.term j).sign : ℝ) * (lobachevsky (π * (D.term j).realArg x') / π))) +
        ((D.term j).slack c + (D.term j).twistSlack ((D.term j).arg (complexPoint x₀ v)) +
          (D.term j).twistStart x₀ c) -
        π * (((D.term j).sign : ℝ) * (D.term j).dir v *
          ((∑ i, (D.term j).coeff i * σ i : ℤ) : ℝ)) / c := fun j => by
    have h := sign_mul_log_norm_twistProduct_le (D.term j) hc (v := v) (hx j).1 (hx j).2 hσ
    have hd := neg_sign_mul_lobachevsky_le hc0 ((D.term j).sign : ℝ) ((D.term j).shift).re
      ((D.term j).realArg x') (hshift j)
    have hend : lobachevsky (π * (((∑ i, (D.term j).coeff i * σ i + (D.term j).offset -
        (D.term j).atN : ℤ) + 1 / 2 + (D.term j).realArg x₀) / c)) =
        lobachevsky (π * ((D.term j).realArg x' + ((D.term j).shift).re / c)) := by
      rw [show π * ((D.term j).realArg x' + ((D.term j).shift).re / c) =
          π * (((∑ i, (D.term j).coeff i * σ i + (D.term j).offset - (D.term j).atN : ℤ) + 1 / 2 +
            (D.term j).realArg x₀) / c) + ((D.term j).atN : ℤ) * π by
        simp only [DilogTerm.realArg, DilogTerm.shift, hx', mul_add, mul_div_assoc']
        push_cast
        simp only [sum_add_distrib, ← sum_div, ← sum_mul]
        simp
        field_simp
        ring]
      exact ((show Function.Periodic lobachevsky π from lobachevsky_add_pi).int_mul _ _).symm
    rw [hend] at h
    rw [DilogTerm.slack, DilogTerm.twistStart]
    have hπ : 0 ≤ |((D.term j).sign : ℝ)| * (π / 20) := by positivity
    linarith [mul_comm (Real.log ‖P j‖) ((D.term j).sign : ℝ)]
  have hlin : (∑ i, -(2 * π * v i * (slopeExponent D σ i : ℤ)) / (c : ℝ)) -
      ∑ j, π * (((D.term j).sign : ℝ) * (D.term j).dir v *
        ((∑ i, (D.term j).coeff i * σ i : ℤ) : ℝ)) / c ≤ ∑ i, max 0 (D.twistSlope v i) := by
    have e : (∑ i, -(2 * π * v i * (slopeExponent D σ i : ℤ)) / (c : ℝ)) -
        ∑ j, π * (((D.term j).sign : ℝ) * (D.term j).dir v *
          ((∑ i, (D.term j).coeff i * σ i : ℤ) : ℝ)) / c =
        ∑ i, D.twistSlope v i * ((σ i : ℝ) / c) := by
      simp only [hslope, DilogData.twistSlope, Int.cast_sum, Int.cast_mul, sub_mul, neg_mul,
        sum_sub_distrib, mul_sum, sum_mul, sum_div, neg_div, sum_neg_distrib]
      rw [sum_comm (f := fun j i => π * (((D.term j).sign : ℝ) * (D.term j).dir v *
        (((D.term j).coeff i : ℝ) * σ i)) / c)]
      congr 1
      · congr 1
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
      · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨s0, s1⟩ := Finset.mem_Ico.1 (hσ i)
    have h0 : (0 : ℝ) ≤ (σ i : ℝ) / c := div_nonneg (Int.cast_nonneg s0) hcR.le
    have h1 : (σ i : ℝ) / c ≤ 1 := (div_le_one hcR).2 (by exact_mod_cast s1.le)
    rcases le_total 0 (D.twistSlope v i) with h | h
    · exact (mul_le_of_le_one_right h h1).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h h0).trans (le_max_left _ _)
  refine (add_le_add le_rfl (sum_le_sum fun j _ => hterm j)).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, DilogData.realValue, mul_neg, mul_sum, sum_neg_distrib]
  linarith

end VolumeConjecture.ModularityAux

end
