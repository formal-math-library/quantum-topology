/-
Tests for the explicit quantum invariants of surgeries on the figure-eight knot.
-/
import Canon.Published3.JonesFunction.FigureEight.Sanity
import Canon.Published3.WRT.FigureEightSurgeryValue

/-!
# Tests for the explicit quantum invariants of surgeries on the figure-eight knot

* At the level `3` all values are `1` (`level_three`).  The values at the level `5` are given in
  closed form (`level_five`), and two of them are computed (`level_five_zero`, `im_level_five_one`).
* Opposite slopes have complex conjugate values, as the figure-eight knot is its own mirror image
  (`value_neg`).
* The inner sum is the coloured Jones function of the figure-eight knot
  (`value_eq_sum_figureEight`).
-/

namespace Published3.FigureEightSurgeryValueSanity

open Complex

/-- The powers of the root of unity `A`. -/
theorem coe_root_zpow (r : ℕ) (m : ℤ) :
    ((_root_.WRT.IsSO3Value.root r ^ m : ℂˣ) : ℂ) = exp (m * (Real.pi * I / r)) := by
  rw [Units.val_zpow_eq_zpow_val, _root_.WRT.IsSO3Value.root, Units.val_mk0, exp_int_mul]

/-- The sines are differences of powers of `A²`. -/
theorem two_I_mul_sin (r : ℕ) (m : ℤ) :
    2 * I * sin (2 * m * Real.pi / r) =
      (((_root_.WRT.IsSO3Value.root r ^ 2) ^ m : ℂˣ) : ℂ) -
        (((_root_.WRT.IsSO3Value.root r ^ 2) ^ (-m) : ℂˣ) : ℂ) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, coe_root_zpow, coe_root_zpow, sin]
  have e₁ : (((2 : ℕ) * m : ℤ) : ℂ) * (Real.pi * I / r) = 2 * m * Real.pi / r * I := by
    push_cast
    ring
  have e₂ : (((2 : ℕ) * -m : ℤ) : ℂ) * (Real.pi * I / r) = -(2 * m * Real.pi / r) * I := by
    push_cast
    ring
  rw [e₁, e₂]
  linear_combination (exp (-(2 * m * Real.pi / r) * I) - exp (2 * m * Real.pi / r * I)) * I_sq

/-- The root of unity at the level `r`. -/
theorem root_pow (r : ℕ) (hr : r ≠ 0) : _root_.WRT.IsSO3Value.root r ^ r = -1 := by
  apply Units.ext
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [← zpow_natCast, coe_root_zpow]
  push_cast
  rw [mul_div_cancel₀ _ hr', exp_pi_mul_I]

/-- At the level `3` the theory is trivial: all invariants are `1`. -/
theorem level_three (p : ℤ) : figureEightSurgeryValue 3 p = 1 := by
  have h₀ : sin (2 * ((0 : ℕ) + 1) * Real.pi / (3 : ℕ)) = (√3 / 2 : ℝ) := by
    rw [← Real.sin_pi_div_three, ← Real.sin_pi_sub, ofReal_sin]
    congr 1
    push_cast
    ring
  have h₁ : sin (2 * (1 + 1) * Real.pi / (3 : ℕ)) = -(√3 / 2 : ℝ) := by
    rw [← Real.sin_pi_div_three, ← ofReal_neg, ← Real.sin_add_pi, ofReal_sin]
    congr 1
    push_cast
    ring
  have h₃ : ((√3 / 2 : ℝ) : ℂ) ^ 2 = 3 / 4 := by
    rw [← ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hA := root_pow 3 (by norm_num)
  rw [figureEightSurgeryValue]
  generalize _root_.WRT.IsSO3Value.root 3 = A at *
  have hA' : (-A) ^ (p * (1 ^ 2 + 2 * 1)) = 1 := by
    have : (-A) ^ (3 : ℤ) = 1 := by
      exact_mod_cast (by rw [Odd.neg_pow (by decide), hA, neg_neg] : (-A) ^ 3 = 1)
    rw [mul_comm, zpow_mul]
    norm_num [this]
  have he : exp (p.sign * (3 / (3 : ℕ) + ((3 : ℕ) + 1) / 4) * Real.pi * I) = 1 := by
    rw [exp_eq_one_iff]
    exact ⟨p.sign, by push_cast; ring⟩
  have hk : JonesFunction.cyclotomicFactor (A ^ 4) (A ^ (4 * (1 + 1))) 1 = (0 : ℂ) := by
    have hx : A ^ (4 * (1 + 1)) = (A ^ 4)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_add, show 4 * (1 + 1) + 4 = 3 * 4 from rfl, pow_mul, hA]
      norm_num
    rw [JonesFunction.cyclotomicFactor_one, hx, inv_inv]
    ring
  rw [he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, JonesFunction.cyclotomicFactor_zero,
    hk, h₀, h₁, Nat.cast_one, hA', neg_sq, h₃]
  norm_num

/-- The powers of a number of absolute value one are inverse to their complex conjugates. -/
theorem conj_zpow {u : ℂˣ} (hu : (starRingEnd ℂ) (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ)) (m : ℤ) :
    (starRingEnd ℂ) ((u ^ m : ℂˣ) : ℂ) = ((u ^ (-m) : ℂˣ) : ℂ) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu, ← Units.val_zpow_eq_zpow_val, inv_zpow, zpow_neg]

/-- The cyclotomic factors are real at numbers of absolute value one. -/
theorem conj_cyclotomicFactor {q x : ℂˣ} (hq : (starRingEnd ℂ) (q : ℂ) = ((q⁻¹ : ℂˣ) : ℂ))
    (hx : (starRingEnd ℂ) (x : ℂ) = ((x⁻¹ : ℂˣ) : ℂ)) (k : ℕ) :
    (starRingEnd ℂ) (JonesFunction.cyclotomicFactor q x k) =
      JonesFunction.cyclotomicFactor q x k := by
  have hq' : (starRingEnd ℂ) ((q⁻¹ : ℂˣ) : ℂ) = q := by rw [← hq, conj_conj]
  have hx' : (starRingEnd ℂ) ((x⁻¹ : ℂˣ) : ℂ) = x := by rw [← hx, conj_conj]
  rw [JonesFunction.cyclotomicFactor_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_sub, map_add, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow,
    map_pow, hq, hq', hx, hx']
  ring

/-- The figure-eight knot is its own mirror image, so that the surgeries with the slopes `p` and
`-p` give the same manifold with opposite orientations: their values are complex conjugates. -/
theorem value_neg (r : ℕ) (p : ℤ) :
    figureEightSurgeryValue r (-p) = (starRingEnd ℂ) (figureEightSurgeryValue r p) := by
  have hA : (starRingEnd ℂ) ((_root_.WRT.IsSO3Value.root r : ℂˣ) : ℂ) =
      (((_root_.WRT.IsSO3Value.root r)⁻¹ : ℂˣ) : ℂ) := by
    rw [← zpow_neg_one, coe_root_zpow, _root_.WRT.IsSO3Value.root, Units.val_mk0, ← exp_conj]
    congr 1
    simp [conj_ofReal]
    ring
  simp only [figureEightSurgeryValue, map_mul, map_div₀, map_sum, map_pow, ← exp_conj]
  generalize _root_.WRT.IsSO3Value.root r = A at hA ⊢
  have hpow (m : ℕ) : (starRingEnd ℂ) ((A ^ m : ℂˣ) : ℂ) = (((A ^ m)⁻¹ : ℂˣ) : ℂ) := by
    simpa using conj_zpow hA m
  have hneg : (starRingEnd ℂ) ((-A : ℂˣ) : ℂ) = (((-A)⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_neg, map_neg, hA, inv_neg, Units.val_neg]
  congr 1
  · congr 1
    · simp [map_ofNat]
    · congr 1
      simp [conj_ofReal, Int.sign_neg, map_ofNat]
  · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
    rw [conj_cyclotomicFactor (hpow _) (hpow _), conj_zpow hneg, neg_mul, ← sin_conj]
    simp [conj_ofReal, map_ofNat]

/-- The sum over `k` is the value of the coloured Jones function of the figure-eight knot, so that
the value is the surgery formula for this knot. -/
theorem value_eq_sum_figureEight (r : ℕ) (p : ℤ) :
    figureEightSurgeryValue r p =
      2 / r * exp (p.sign * (3 / r + (r + 1) / 4) * Real.pi * I) * (sin (2 * Real.pi / r) *
        ∑ n ∈ Finset.range (r - 1), sin (2 * (n + 1) * Real.pi / r) *
          (((-_root_.WRT.IsSO3Value.root r) ^ (p * (n ^ 2 + 2 * n)) : ℂˣ) : ℂ) *
            JonesFunction.figureEight (_root_.WRT.IsSO3Value.root r) (n + 1)) := by
  generalize hA : _root_.WRT.IsSO3Value.root r = A
  have hs (n : ℕ) : sin (2 * (n + 1) * Real.pi / r) =
      sin (2 * Real.pi / r) * QuantumGroup.qInt (A ^ 2) (n + 1) := by
    have h₁ := two_I_mul_sin r 1
    have h₂ := two_I_mul_sin r (n + 1)
    rw [hA, zpow_one, zpow_neg_one, Int.cast_one, mul_one] at h₁
    rw [hA, ← QuantumGroup.sub_inv_mul_qInt, ← h₁] at h₂
    push_cast at h₂
    linear_combination -I / 2 * h₂ + (sin (2 * (n + 1) * Real.pi / r) -
      sin (2 * Real.pi / r) * QuantumGroup.qInt (A ^ 2) (n + 1)) * I_sq
  have hf (n : ℕ) : JonesFunction.figureEight A (n + 1) = QuantumGroup.qInt (A ^ 2) (n + 1) *
      ∑ k ∈ Finset.range (n + 1), JonesFunction.cyclotomicFactor (A ^ 4) (A ^ (4 * (n + 1))) k := by
    rw [JonesFunction.figureEight, show ((n : ℤ) + 1).natAbs = n + 1 by omega]
    congr 1
  rw [figureEightSurgeryValue, hA]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hf, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs]
  ring

/-- At the level `5` the root of unity is given by the golden ratio. -/
theorem root_five_add_inv : ((_root_.WRT.IsSO3Value.root 5 : ℂˣ) : ℂ) +
    (((_root_.WRT.IsSO3Value.root 5)⁻¹ : ℂˣ) : ℂ) = ((1 + √5) / 2 : ℝ) := by
  have e₁ := coe_root_zpow 5 1
  have e₂ := coe_root_zpow 5 (-1)
  have e₃ : ((1 + √5) / 2 : ℝ) = 2 * Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    ring
  rw [zpow_one] at e₁
  rw [zpow_neg_one] at e₂
  rw [e₁, e₂, e₃, ofReal_mul, ofReal_cos, cos]
  push_cast
  ring_nf

/-- The values at the level `5`. -/
theorem level_five (p : ℤ) : figureEightSurgeryValue 5 p =
    exp (p.sign * (21 / 10) * Real.pi * I) * ((5 + √5 : ℝ) / 10 + 2 * (√5 : ℝ) / 5 *
      (((-_root_.WRT.IsSO3Value.root 5) ^ (3 * p) : ℂˣ) : ℂ)) := by
  have h₁ := two_I_mul_sin 5 1
  have h₂ := two_I_mul_sin 5 2
  have h₃ := two_I_mul_sin 5 3
  have h₄ := two_I_mul_sin 5 4
  have hA₅ := root_pow 5 (by norm_num)
  have hφ := root_five_add_inv
  have hs : ((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 := by
    have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination this / 4
  have hs' : (((1 + √5) / 2 : ℝ) : ℂ) ^ 2 = ((1 + √5) / 2 : ℝ) + 1 := by exact_mod_cast hs
  have hE : exp (p.sign * (3 / (5 : ℕ) + ((5 : ℕ) + 1) / 4) * Real.pi * I) =
      exp (p.sign * (21 / 10) * Real.pi * I) := by
    norm_num
  rw [figureEightSurgeryValue, hE]
  rw [← hφ] at hs'
  generalize _root_.WRT.IsSO3Value.root 5 = A at *
  generalize exp (p.sign * (21 / 10) * Real.pi * I) = E
  have hn : (-A) ^ (5 : ℤ) = 1 := by
    exact_mod_cast (by rw [Odd.neg_pow (by decide), hA₅, neg_neg] : (-A) ^ 5 = 1)
  have u₂ : (-A) ^ (p * (2 ^ 2 + 2 * 2)) = (-A) ^ (3 * p) := by
    rw [show p * (2 ^ 2 + 2 * 2) = 5 * p + 3 * p by ring, zpow_add, zpow_mul, hn, one_zpow, one_mul]
  have u₃ : (-A) ^ (p * (3 ^ 2 + 2 * 3)) = 1 := by
    rw [show p * (3 ^ 2 + 2 * 3) = 5 * (3 * p) by ring, zpow_mul, hn, one_zpow]
  have u₁ : (-A) ^ (p * (1 ^ 2 + 2 * 1)) = (-A) ^ (3 * p) := by
    rw [show p * (1 ^ 2 + 2 * 1) = 3 * p by ring]
  have hA := congrArg Units.val hA₅
  simp only [Finset.sum_range_succ, JonesFunction.cyclotomicFactor_zero,
    JonesFunction.cyclotomicFactor_succ, Nat.cast_ofNat, Nat.cast_one, u₁, u₂, u₃]
  generalize (-A) ^ (3 * p) = u
  norm_num at h₁ h₂ h₃ h₄ hA hs' hφ ⊢
  simp only [← pow_mul] at h₂ h₃ h₄ ⊢
  norm_num at h₂ h₃ h₄ ⊢
  have i₁ : (A : ℂ)⁻¹ = -A ^ 4 := inv_eq_of_mul_eq_one_right (by linear_combination -hA)
  have i₂ : ((A : ℂ) ^ 2)⁻¹ = -A ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination -hA)
  have i₄ : ((A : ℂ) ^ 4)⁻¹ = -A := inv_eq_of_mul_eq_one_right (by linear_combination -hA)
  have i₆ : ((A : ℂ) ^ 6)⁻¹ = A ^ 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (A ^ 5 - 1) * hA)
  have i₈ : ((A : ℂ) ^ 8)⁻¹ = A ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (A ^ 5 - 1) * hA)
  have a₆ : (A : ℂ) ^ 6 = -A := by linear_combination A * hA
  have a₈ : (A : ℂ) ^ 8 = -A ^ 3 := by linear_combination A ^ 3 * hA
  have a₁₂ : (A : ℂ) ^ 12 = A ^ 2 := by linear_combination (A ^ 7 - A ^ 2) * hA
  have a₁₆ : (A : ℂ) ^ 16 = -A := by linear_combination (A ^ 11 - A ^ 6 + A) * hA
  have hsq {s x : ℂ} (h : 2 * I * s = x) : s ^ 2 = -x ^ 2 / 4 := by
    linear_combination -(2 * I * s + x) / 4 * h + s ^ 2 * I_sq
  have h₅ : (√5 : ℂ) = 2 * (A - A ^ 4) - 1 := by
    rw [i₁] at hφ
    linear_combination -2 * hφ
  rw [hsq h₁, hsq h₂, hsq h₃, hsq h₄, a₁₆, a₁₂, inv_neg, i₆, i₈, a₈, a₆, i₄, i₂, i₁, h₅]
  rw [i₁] at hs'
  have hc : (A : ℂ) ^ 4 - A ^ 3 + A ^ 2 - A + 1 = 0 := by
    linear_combination hs' + (2 - A ^ 3) * hA
  linear_combination E * (-2 / 5 - 3 / 5 * A - 1 / 5 * A ^ 2 + u * (2 / 5 - 2 / 5 * A - A ^ 2 -
    2 / 5 * A ^ 3 + 2 / 5 * A ^ 4 + 2 / 5 * A ^ 7 + 1 / 5 * A ^ 8)) * hc

/-- The surgery with the slope `0` is a torus bundle over the circle; its value at the level `5` is
the golden ratio. -/
theorem level_five_zero : figureEightSurgeryValue 5 0 = ((1 + √5) / 2 : ℝ) := by
  rw [level_five, mul_zero, zpow_zero, Int.sign_zero]
  norm_num
  ring

/-- The surgery with the slope `1` is the Brieskorn sphere `Σ(2, 3, 7)`, up to orientation; its
value at the level `5` has the imaginary part `-1/2`. -/
theorem im_level_five_one : (figureEightSurgeryValue 5 1).im = -1 / 2 := by
  have h₀ : exp ((1 : ℤ).sign * (21 / 10) * Real.pi * I) = exp ((Real.pi / 10 : ℝ) * I) := by
    rw [Int.sign_one, exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  have h₁ : exp ((Real.pi / 10 : ℝ) * I) *
      (((-_root_.WRT.IsSO3Value.root 5) ^ (3 * 1 : ℤ) : ℂˣ) : ℂ) =
        exp ((-(3 * Real.pi / 10) : ℝ) * I) := by
    have h : -_root_.WRT.IsSO3Value.root 5 = _root_.WRT.IsSO3Value.root 5 ^ (6 : ℤ) := by
      rw [show (6 : ℤ) = (5 : ℕ) + 1 by norm_num, zpow_add, zpow_natCast, root_pow 5 (by norm_num),
        zpow_one, neg_one_mul]
    rw [h, ← zpow_mul, coe_root_zpow, ← exp_add, exp_eq_exp_iff_exists_int]
    exact ⟨2, by push_cast; ring⟩
  have h₅ : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s₁ : Real.sin (Real.pi / 10) = (√5 - 1) / 4 := by
    rw [← Real.cos_pi_div_two_sub, show Real.pi / 2 - Real.pi / 10 = 2 * (Real.pi / 5) by ring,
      Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination h₅ / 8
  have s₃ : Real.sin (3 * Real.pi / 10) = (1 + √5) / 4 := by
    rw [← Real.cos_pi_div_two_sub, show Real.pi / 2 - 3 * Real.pi / 10 = Real.pi / 5 by ring,
      Real.cos_pi_div_five]
  have h : figureEightSurgeryValue 5 1 = ((5 + √5) / 10 : ℝ) * exp ((Real.pi / 10 : ℝ) * I) +
      (2 * √5 / 5 : ℝ) * exp ((-(3 * Real.pi / 10) : ℝ) * I) := by
    rw [level_five, h₀, ← h₁]
    push_cast
    ring
  rw [h, add_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im,
    Real.sin_neg, s₁, s₃]
  linear_combination -3 / 40 * h₅

end Published3.FigureEightSurgeryValueSanity
