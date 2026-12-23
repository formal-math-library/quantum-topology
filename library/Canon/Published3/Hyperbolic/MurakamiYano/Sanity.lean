import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Published3.Hyperbolic.MurakamiYano

/-!
# Tests for the critical points of Murakami and Yano's potential

The zeros of the function are the critical points of the potential on the unit circle. For the
regular ideal octahedron they are `±i`.
-/

namespace Published3.MurakamiYanoSanity

open Complex

/-- The derivative of a dilogarithm of the potential at a point of the unit circle. -/
theorem hasDerivAt_dilog_mul {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) (h : 1 - z * c ≠ 0) :
    HasDerivAt (fun z => dilog (z * c)) (-(log (1 - z * c)) / z) z := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)
  have hn : ‖z * c‖ = 1 := by rw [norm_mul, hz, hc, one_mul]
  have h1 : 1 - z * c ∈ slitPlane := by
    refine Or.inl (sub_pos.2 (((re_le_norm _).trans_eq hn).lt_of_ne fun h2 => h ?_))
    have h3 : (z * c).im = 0 := by
      by_contra h4
      exact absurd (abs_re_lt_norm.2 h4) (by rw [h2, hn]; norm_num)
    rw [sub_eq_zero]
    exact Complex.ext h2.symm h3.symm
  have h2 := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (mul_ne_zero hz0 hc0) h1).comp z
    ((hasDerivAt_id z).mul_const c)
  refine h2.congr_deriv ?_
  field_simp

/-- The factors of the equation in terms of the point of the unit circle. -/
theorem one_sub_exp (x : ℝ) : 1 - exp (2 * x * I) = -2 * I * Real.sin x * exp (x * I) := by
  have h : exp (2 * x * I) = exp (x * I) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have h' : exp (-x * I) * exp (x * I) = 1 := by rw [← exp_add]; simp
  rw [h, ofReal_sin, Complex.sin]
  linear_combination (exp (-x * I) * exp (x * I) - exp (x * I) ^ 2) * I_sq - h'

theorem one_add_exp (x : ℝ) : 1 + exp (2 * x * I) = 2 * Real.cos x * exp (x * I) := by
  have h : exp (2 * x * I) = exp (x * I) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have h' : exp (-x * I) * exp (x * I) = 1 := by rw [← exp_add]; simp
  rw [h, ofReal_cos, Complex.cos]
  linear_combination -h'

/-- The potential in terms of the half sums of angles. -/
theorem potential_eq (α : Fin 6 → ℝ) : murakamiYanoPotential α = fun z =>
    1 / 2 * (dilog (z * 1) + ∑ j, dilog (z * exp (2 * quadrilateralHalfSum α j * I)) -
      ∑ i, dilog (z * -exp (2 * triangleHalfSum α i * I))) := by
  have h3 (a b c : ℝ) : exp (I * a) * exp (I * b) * exp (I * c) =
      exp (2 * ((a + b + c) / 2 : ℝ) * I) := by
    rw [← exp_add, ← exp_add]
    push_cast
    ring_nf
  have h4 (a b c d : ℝ) : exp (I * a) * exp (I * b) * exp (I * c) * exp (I * d) =
      exp (2 * ((a + b + c + d) / 2 : ℝ) * I) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    push_cast
    ring_nf
  funext z
  simp only [murakamiYanoPotential, edgeParameter, Fin.sum_univ_succ, quadrilateralHalfSum,
    triangleHalfSum, Matrix.cons_val, Matrix.cons_val_succ, ← h4, Finset.univ_eq_empty,
    Finset.sum_empty]
  simp only [← h3]
  ring_nf

/-- **The zeros of the function are the critical points of the potential on the unit circle**, as
far as no factor of the function vanishes. -/
theorem isMurakamiYanoCritical_iff (α : Fin 6 → ℝ) {y : ℝ}
    (hc : ∀ i, Real.cos (y + triangleHalfSum α i) ≠ 0) (hs : Real.sin y ≠ 0)
    (hs' : ∀ j, Real.sin (y + quadrilateralHalfSum α j) ≠ 0) :
    IsMurakamiYanoCritical α (exp (2 * y * I)) ↔ murakamiYanoCritical α y = 0 := by
  set z := exp (2 * y * I) with hz
  have hz0 : z ≠ 0 := exp_ne_zero _
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show (2 * y * I : ℂ) = ((2 * y : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hn (x : ℝ) : ‖exp (2 * x * I)‖ = 1 := by
    rw [show (2 * x * I : ℂ) = ((2 * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hmul (x : ℝ) : z * exp (2 * x * I) = exp (2 * (y + x : ℝ) * I) := by
    rw [hz, ← exp_add]
    push_cast
    ring_nf
  have h1 : 1 - z * 1 = -2 * I * Real.sin y * exp (y * I) := by rw [mul_one, hz, one_sub_exp]
  have h2 (j) : 1 - z * exp (2 * quadrilateralHalfSum α j * I) =
      -2 * I * Real.sin (y + quadrilateralHalfSum α j) *
        exp ((y + quadrilateralHalfSum α j : ℝ) * I) := by
    rw [hmul, one_sub_exp]
  have h3 (i) : 1 - z * -exp (2 * triangleHalfSum α i * I) =
      2 * Real.cos (y + triangleHalfSum α i) * exp ((y + triangleHalfSum α i : ℝ) * I) := by
    rw [mul_neg, sub_neg_eq_add, hmul, one_add_exp]
  have n1 : 1 - z * 1 ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (by simp) (ofReal_ne_zero.2 hs)) (exp_ne_zero _)
  have n2 (j) : 1 - z * exp (2 * quadrilateralHalfSum α j * I) ≠ 0 := by
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (by simp) (ofReal_ne_zero.2 (hs' j))) (exp_ne_zero _)
  have n3 (i) : 1 - z * -exp (2 * triangleHalfSum α i * I) ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (mul_ne_zero (by simp) (ofReal_ne_zero.2 (hc i))) (exp_ne_zero _)
  set L : ℂ := ∑ i, log (1 - z * -exp (2 * triangleHalfSum α i * I)) - log (1 - z * 1) -
    ∑ j, log (1 - z * exp (2 * quadrilateralHalfSum α j * I)) with hL
  have hd : HasDerivAt (murakamiYanoPotential α) (L / 2 / z) z := by
    rw [potential_eq]
    have e1 := hasDerivAt_dilog_mul (norm_one (α := ℂ)) hz1 n1
    have e2 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      hasDerivAt_dilog_mul (hn (quadrilateralHalfSum α j)) hz1 (n2 j)
    have e3 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      hasDerivAt_dilog_mul ((norm_neg _).trans (hn (triangleHalfSum α i))) hz1 (n3 i)
    refine (((e1.add e2).sub e3).const_mul (1 / 2)).congr_deriv ?_
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hL]
    ring
  have hE : exp (y * I) * ∏ j, exp ((y + quadrilateralHalfSum α j : ℝ) * I) =
      ∏ i, exp ((y + triangleHalfSum α i : ℝ) * I) := by
    rw [← exp_sum, ← exp_sum, ← exp_add]
    simp only [Fin.sum_univ_succ, quadrilateralHalfSum, triangleHalfSum, Matrix.cons_val,
      Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    push_cast
    ring_nf
  have hexp : exp L = 1 ↔ murakamiYanoCritical α y = 0 := by
    rw [hL, exp_sub, exp_sub, exp_sum, exp_sum, exp_log n1, Finset.prod_congr rfl fun i _ =>
      exp_log (n3 i), Finset.prod_congr rfl fun j _ => exp_log (n2 j), div_div, div_eq_one_iff_eq
      (mul_ne_zero n1 (Finset.prod_ne_zero_iff.2 fun j _ => n2 j)), h1,
      Finset.prod_congr rfl fun i _ => h3 i, Finset.prod_congr rfl fun j _ => h2 j,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← hE, Finset.prod_const, Finset.prod_const, Finset.card_fin,
      Finset.card_fin, ← sub_eq_zero, ← ofReal_eq_zero (z := murakamiYanoCritical α y)]
    have hne : 16 * (exp (y * I) * ∏ j, exp ((y + quadrilateralHalfSum α j : ℝ) * I)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (exp_ne_zero _)
        (Finset.prod_ne_zero_iff.2 fun j _ => exp_ne_zero _))
    refine (Eq.congr_left ?_).trans (mul_eq_zero_iff_left hne)
    rw [murakamiYanoCritical]
    push_cast
    linear_combination (-16 * (exp (y * I) * ∏ j, exp ((y + quadrilateralHalfSum α j) * I)) *
      sin y * ∏ j, sin (y + quadrilateralHalfSum α j)) * I_pow_four
  rw [← hexp, exp_eq_one_iff]
  constructor
  · rintro ⟨-, k, hk⟩
    have h := hd.unique hk
    rw [div_left_inj' hz0] at h
    exact ⟨k, by linear_combination 2 * h⟩
  · rintro ⟨k, hk⟩
    exact ⟨hz0, k, hd.congr_deriv (by rw [hk]; ring)⟩

/-- For the regular ideal octahedron, a truncated tetrahedron whose angles vanish, the function is
`cos 2y`, and the critical points are `±i`. -/
theorem murakamiYanoCritical_zero (y : ℝ) : murakamiYanoCritical 0 y = Real.cos (2 * y) := by
  simp only [murakamiYanoCritical, triangleHalfSum, quadrilateralHalfSum, Fin.prod_univ_succ,
    Matrix.cons_val, Matrix.cons_val_succ, Pi.zero_apply, add_zero, zero_div,
    Finset.univ_eq_empty, Finset.prod_empty]
  rw [Real.cos_two_mul']
  linear_combination (Real.cos y ^ 2 - Real.sin y ^ 2) * Real.cos_sq_add_sin_sq y

/-- The function depends on the point of the unit circle only. -/
theorem murakamiYanoCritical_add_pi (α : Fin 6 → ℝ) (y : ℝ) :
    murakamiYanoCritical α (y + Real.pi) = murakamiYanoCritical α y := by
  simp only [murakamiYanoCritical, add_right_comm y Real.pi, Real.cos_add_pi, Real.sin_add_pi,
    Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
  ring

end Published3.MurakamiYanoSanity
