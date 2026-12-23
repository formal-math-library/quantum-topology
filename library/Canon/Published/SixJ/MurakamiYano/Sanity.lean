import Canon.Published.SixJ.MurakamiYano

/-!
# The saddle point equation of Murakami and Yano: values and first properties

The discriminant of the quadratic polynomial is the determinant of the Gram matrix of the dihedral
angles, up to a factor, and for hyperbolic tetrahedra the saddle points have the absolute value
`1`. For the angles `0`, those of the regular ideal octahedron seen as a truncated tetrahedron, they
are `√-1` and `-√-1`.
-/

namespace Published.SixJ.Sanity

open Polynomial Tetrahedron ComplexConjugate

section Coefficients

variable {R : Type*} [CommRing R] (A : Fin 6 → R)

/-- Multiplied by `z`, the polynomial is the difference of the two products. -/
theorem murakamiYanoPolynomial_mul_X :
    murakamiYanoPolynomial A * X =
      (1 + C (A 0 * A 1 * A 2) * X) * (1 + C (A 0 * A 4 * A 5) * X) *
          (1 + C (A 3 * A 1 * A 5) * X) * (1 + C (A 3 * A 4 * A 2) * X) -
        (1 - X) * (1 - C (A 0 * A 1 * A 3 * A 4) * X) * (1 - C (A 0 * A 2 * A 3 * A 5) * X) *
          (1 - C (A 1 * A 2 * A 4 * A 5) * X) := by
  rw [murakamiYanoPolynomial]
  conv_rhs => rw [← divX_mul_X_add ((1 + C (A 0 * A 1 * A 2) * X) * (1 + C (A 0 * A 4 * A 5) * X) *
          (1 + C (A 3 * A 1 * A 5) * X) * (1 + C (A 3 * A 4 * A 2) * X) -
        (1 - X) * (1 - C (A 0 * A 1 * A 3 * A 4) * X) * (1 - C (A 0 * A 2 * A 3 * A 5) * X) *
          (1 - C (A 1 * A 2 * A 4 * A 5) * X))]
  simp [coeff_zero_eq_eval_zero]

/-- The polynomial is quadratic, with these coefficients. -/
theorem murakamiYanoPolynomial_eq :
    murakamiYanoPolynomial A =
      C (A 0 * A 1 * A 2 * A 3 * A 4 * A 5 *
          (A 0 * A 3 + A 1 * A 4 + A 2 * A 5 + A 0 * A 1 * A 5 + A 0 * A 2 * A 4 +
            A 1 * A 2 * A 3 + A 3 * A 4 * A 5 + A 0 * A 1 * A 2 * A 3 * A 4 * A 5)) * X ^ 2 +
        C (A 1 * A 2 * A 4 * A 5 * (A 0 ^ 2 + A 3 ^ 2 - 1 - (A 0 * A 3) ^ 2) +
          A 0 * A 2 * A 3 * A 5 * (A 1 ^ 2 + A 4 ^ 2 - 1 - (A 1 * A 4) ^ 2) +
          A 0 * A 1 * A 3 * A 4 * (A 2 ^ 2 + A 5 ^ 2 - 1 - (A 2 * A 5) ^ 2)) * X +
        C (1 + A 0 * A 1 * A 3 * A 4 + A 0 * A 2 * A 3 * A 5 + A 1 * A 2 * A 4 * A 5 +
          A 0 * A 1 * A 2 + A 0 * A 4 * A 5 + A 3 * A 1 * A 5 + A 3 * A 4 * A 2) := by
  refine isRegular_X.right ?_
  beta_reduce
  rw [murakamiYanoPolynomial_mul_X]
  simp only [map_mul, map_add, map_sub, map_one, map_pow]
  ring

/-- For the angles `0` the polynomial is `8 (z² + 1)`. -/
theorem murakamiYanoPolynomial_one :
    murakamiYanoPolynomial (fun _ => (1 : R)) = C 8 * (X ^ 2 + 1) := by
  rw [murakamiYanoPolynomial_eq]
  norm_num
  ring

/-- A value of the polynomial with six different coefficients. -/
theorem eval_murakamiYanoPolynomial :
    (murakamiYanoPolynomial ![(1 : ℤ), 2, 3, 5, 7, 11]).eval 1 = 7 * 78 * 111 * 106 := by
  rw [murakamiYanoPolynomial_eq]
  simp

end Coefficients

/-- The saddle points of the regular ideal octahedron are `√-1` and `-√-1`. -/
theorem isRoot_murakamiYanoPolynomial_one (z : ℂ) :
    (murakamiYanoPolynomial fun _ => (1 : ℂ)).IsRoot z ↔ z = Complex.I ∨ z = -Complex.I := by
  rw [murakamiYanoPolynomial_one, IsRoot.def, ← sq_eq_sq_iff_eq_or_eq_neg, Complex.I_sq,
    eq_neg_iff_add_eq_zero]
  simp

section Angles

variable {A : Fin 6 → ℂ} {α : Fin 6 → ℝ} (hA : ∀ e, A e = Complex.exp (α e * Complex.I))

/-- The discriminant of a quadratic polynomial from its coefficients. -/
private theorem discrim_eq {p : ℂ[X]} {a b c : ℂ} (h : p = C a * X ^ 2 + C b * X + C c) :
    discrim (p.coeff 2) (p.coeff 1) (p.coeff 0) = discrim a b c := by
  subst h
  simp [coeff_X, coeff_C]

include hA

/-- The discriminant is a multiple of the determinant of the Gram matrix of the dihedral angles. -/
theorem discrim_murakamiYanoPolynomial :
    discrim ((murakamiYanoPolynomial A).coeff 2) ((murakamiYanoPolynomial A).coeff 1)
        ((murakamiYanoPolynomial A).coeff 0) =
      16 * (∏ e, A e) ^ 2 * ((edgeGram fun e => Real.pi - α e).det : ℝ) := by
  have hc (e : Fin 6) : Complex.cos (α e) = (A e + (A e)⁻¹) / 2 := by
    rw [hA, Complex.cos, neg_mul, Complex.exp_neg]
  have h0 (e : Fin 6) : A e ≠ 0 := by
    rw [hA]
    exact Complex.exp_ne_zero _
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have a3 := h0 3
  have a4 := h0 4
  have a5 := h0 5
  rw [discrim_eq (murakamiYanoPolynomial_eq A), discrim, Fin.prod_univ_six]
  simp only [edgeGram, Real.cos_pi_sub, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove, hc]
  field_simp
  ring

omit hA in
/-- A quadratic equation with these coefficients has its roots on the unit circle. -/
private theorem norm_eq_one {P a b c z : ℂ} {r D : ℝ} (hP : ‖P‖ = 1) (hD : D < 0)
    (hac : a = P ^ 2 * conj c) (hr : b = P * r) (hd : b ^ 2 - 4 * a * c = 16 * P ^ 2 * D)
    (hz : a * z ^ 2 + b * z + c = 0) : ‖z‖ = 1 := by
  have hP0 : P ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.1 (by rw [hP]; exact one_ne_zero))
  rw [hac, hr] at hz hd
  have hu : (2 * P * conj c * z + r) ^ 2 = (16 * D : ℝ) := by
    refine mul_left_cancel₀ hP0 ?_
    push_cast
    linear_combination 4 * P ^ 2 * conj c * hz + hd
  have hc : r ^ 2 - 4 * ‖c‖ ^ 2 = 16 * D := by
    have : ((r ^ 2 - 4 * ‖c‖ ^ 2 : ℝ) : ℂ) = (16 * D : ℝ) := by
      refine mul_left_cancel₀ hP0 ?_
      push_cast
      rw [← Complex.conj_mul']
      linear_combination hd
    exact_mod_cast this
  have hw : ‖2 * P * conj c * z‖ = 2 * ‖c‖ * ‖z‖ := by simp [hP]
  generalize 2 * P * conj c * z = w at hu hw
  have h1 := congrArg Complex.re hu
  have h2 := congrArg Complex.im hu
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero] at h1 h2
  have h3 : w.re + r = 0 := by
    by_contra h
    have h4 : w.im = 0 := (mul_eq_zero.1 (by linarith : (w.re + r) * w.im = 0)).resolve_left h
    rw [h4] at h1
    nlinarith [sq_nonneg (w.re + r)]
  have h4 : ‖w‖ ^ 2 = 4 * ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, eq_neg_of_add_eq_zero_left h3]
    rw [h3] at h1
    linarith
  have h5 : 0 < ‖c‖ ^ 2 := by nlinarith [sq_nonneg r]
  rw [hw] at h4
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (mul_left_cancel₀ h5.ne' ?_)
  linarith

/-- For the dihedral angles of a hyperbolic tetrahedron, whose Gram matrix has a negative
determinant, the saddle points have the absolute value `1`. -/
theorem norm_eq_one_of_isRoot (hG : (edgeGram fun e => Real.pi - α e).det < 0) {z : ℂ}
    (hz : (murakamiYanoPolynomial A).IsRoot z) : ‖z‖ = 1 := by
  have h0 (e : Fin 6) : A e ≠ 0 := by
    rw [hA]
    exact Complex.exp_ne_zero _
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have a3 := h0 3
  have a4 := h0 4
  have a5 := h0 5
  have hconj (e : Fin 6) : conj (A e) = (A e)⁻¹ := by
    rw [hA, ← Complex.exp_conj, ← Complex.exp_neg]
    simp
  have hP : ‖∏ e, A e‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun e _ => by rw [hA, Complex.norm_exp_ofReal_mul_I]
  have hd := discrim_murakamiYanoPolynomial hA
  rw [discrim_eq (murakamiYanoPolynomial_eq A), discrim] at hd
  rw [murakamiYanoPolynomial_eq, IsRoot.def] at hz
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (show
      conj ((A 1 * A 2 * A 4 * A 5 * (A 0 ^ 2 + A 3 ^ 2 - 1 - (A 0 * A 3) ^ 2) +
        A 0 * A 2 * A 3 * A 5 * (A 1 ^ 2 + A 4 ^ 2 - 1 - (A 1 * A 4) ^ 2) +
        A 0 * A 1 * A 3 * A 4 * (A 2 ^ 2 + A 5 ^ 2 - 1 - (A 2 * A 5) ^ 2)) / ∏ e, A e) = _ by
    rw [Fin.prod_univ_six]
    simp only [map_add, map_sub, map_mul, map_one, map_pow, map_div₀, hconj]
    field_simp
    ring)
  refine norm_eq_one (r := r) hP hG ?_ ?_ hd hz
  · rw [Fin.prod_univ_six]
    simp only [map_add, map_mul, map_one, hconj]
    field_simp
    ring
  · rw [← hr, mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun e _ => h0 e)]

end Angles

/-- For the dihedral angles of a hyperbolic tetrahedron, the two numbers are roots of the
polynomial. -/
theorem isRoot_murakamiYanoRoot {α : Fin 6 → ℝ}
    (hG : (edgeGram fun e => Real.pi - α e).det < 0)
    (ε : ℤˣ) : (murakamiYanoPolynomial fun e => Complex.exp (α e * Complex.I)).IsRoot
      (murakamiYanoRoot ε α) := by
  have hd := discrim_murakamiYanoPolynomial (α := α) fun _ => rfl
  rw [discrim_eq (murakamiYanoPolynomial_eq _), discrim, Fin.prod_univ_six] at hd
  have hsin (e : Fin 6) : Complex.exp (α e * Complex.I) ^ 2 - 1 =
      2 * Complex.I * Real.sin (α e) * Complex.exp (α e * Complex.I) := by
    have h := Complex.exp_ne_zero (α e * Complex.I)
    rw [Complex.ofReal_sin, Complex.sin, neg_mul, Complex.exp_neg]
    field_simp
    rw [Complex.I_sq]
    ring
  rw [murakamiYanoRoot, Fin.prod_univ_six]
  set D := (edgeGram fun e => Real.pi - α e).det
  have hD : ((D : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = D := by
    rw [← Complex.cpow_nat_mul]
    simp
  generalize (D : ℂ) ^ (1 / 2 : ℂ) = R at hD ⊢
  rw [← hD] at hd
  rw [murakamiYanoPolynomial_eq, IsRoot.def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have s0 := hsin 0
  have s1 := hsin 1
  have s2 := hsin 2
  have s3 := hsin 3
  have s4 := hsin 4
  have s5 := hsin 5
  have a0 := Complex.exp_ne_zero (α 0 * Complex.I)
  have a1 := Complex.exp_ne_zero (α 1 * Complex.I)
  have a2 := Complex.exp_ne_zero (α 2 * Complex.I)
  have a3 := Complex.exp_ne_zero (α 3 * Complex.I)
  have a4 := Complex.exp_ne_zero (α 4 * Complex.I)
  have a5 := Complex.exp_ne_zero (α 5 * Complex.I)
  generalize Complex.exp (α 0 * Complex.I) = A0 at *
  generalize Complex.exp (α 1 * Complex.I) = A1 at *
  generalize Complex.exp (α 2 * Complex.I) = A2 at *
  generalize Complex.exp (α 3 * Complex.I) = A3 at *
  generalize Complex.exp (α 4 * Complex.I) = A4 at *
  generalize Complex.exp (α 5 * Complex.I) = A5 at *
  have hb : A1 * A2 * A4 * A5 * (A0 ^ 2 + A3 ^ 2 - 1 - (A0 * A3) ^ 2) +
      A0 * A2 * A3 * A5 * (A1 ^ 2 + A4 ^ 2 - 1 - (A1 * A4) ^ 2) +
      A0 * A1 * A3 * A4 * (A2 ^ 2 + A5 ^ 2 - 1 - (A2 * A5) ^ 2) =
      4 * (A0 * A1 * A2 * A3 * A4 * A5) *
        (Real.sin (α 0) * Real.sin (α 3) + Real.sin (α 1) * Real.sin (α 4) +
          Real.sin (α 2) * Real.sin (α 5) : ℝ) := by
    trans -(A1 * A2 * A4 * A5 * ((A0 ^ 2 - 1) * (A3 ^ 2 - 1)) +
      A0 * A2 * A3 * A5 * ((A1 ^ 2 - 1) * (A4 ^ 2 - 1)) +
      A0 * A1 * A3 * A4 * ((A2 ^ 2 - 1) * (A5 ^ 2 - 1)))
    · ring
    · rw [s0, s1, s2, s3, s4, s5]
      push_cast
      linear_combination (-4 * (A0 * A1 * A2 * A3 * A4 * A5) *
        (Complex.sin (α 0) * Complex.sin (α 3) + Complex.sin (α 1) * Complex.sin (α 4) +
          Complex.sin (α 2) * Complex.sin (α 5))) * Complex.I_sq
  have hP : A0 * A1 * A2 * A3 * A4 * A5 ≠ 0 := by simp [*]
  have hε : (ε : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [hb] at hd ⊢
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  generalize Real.sin (α 0) * Real.sin (α 3) + _ + _ = S at hd ⊢
  generalize A0 * A1 * A2 * A3 * A4 * A5 = P at *
  generalize A0 * A3 + A1 * A4 + _ + _ + _ + _ + _ + _ = d at *
  generalize (1 : ℂ) + _ + _ + _ + _ + _ + _ + _ = c at *
  have hden : d ≠ 0 := by
    rintro rfl
    have h1 : (S : ℂ) ^ 2 = D := by
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (16 : ℂ) ≠ 0) (pow_ne_zero 2 hP)) ?_
      linear_combination hd + 16 * P ^ 2 * hD
    have h2 : S ^ 2 = D := by exact_mod_cast h1
    exact hG.not_ge (h2 ▸ sq_nonneg S)
  have hz := div_mul_cancel₀ ((-2) * (S + ε * R)) hden
  generalize (-2) * (S + ε * R) / d = z at hz
  refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (mul_ne_zero hP hden)) ?_
  linear_combination 16 * P ^ 2 * R ^ 2 * hε - hd +
    4 * P ^ 2 * (z * d - 2 * (S + ε * R) + 4 * S) * hz

/-- The root `√(-r²)` is `√-1 r`. -/
private theorem cpow_half {r : ℝ} (hr : 0 < r) :
    ((-r ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = r * Complex.I := by
  have h1 : (r * Complex.I).arg = Real.pi / 2 := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_I]
  have h2 := Complex.pow_cpow_nat_inv (x := r * Complex.I) (n := 2) two_ne_zero
    (by rw [h1]; push_cast; linarith [Real.pi_pos]) (by rw [h1]; simp)
  rw [← h2, mul_pow, Complex.I_sq]
  push_cast
  norm_num

/-- The saddle points of the regular ideal octahedron, all of whose angles are counted as `0`. -/
theorem murakamiYanoRoot_zero (ε : ℤˣ) : murakamiYanoRoot ε 0 = -(ε * Complex.I) := by
  have hd : (edgeGram fun _ => Real.pi).det = -4 ^ 2 := by
    simp [edgeGram, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  simp only [murakamiYanoRoot, Pi.zero_apply, sub_zero, hd, cpow_half four_pos]
  simp
  ring

/-- The saddle points of the spherical tetrahedron with six right angles. -/
theorem murakamiYanoRoot_right (ε : ℤˣ) :
    murakamiYanoRoot ε (fun _ => Real.pi / 2) = (3 + ε) * (1 - Complex.I) / 4 := by
  have hd : (edgeGram fun _ => Real.pi - Real.pi / 2).det = 1 := by
    simp [edgeGram, Real.cos_pi_sub, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have he : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hden : -4 - 4 * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  simp only [murakamiYanoRoot, hd, he, Fin.prod_univ_six, Real.sin_pi_div_two, Complex.I_mul_I]
  rw [div_eq_iff (by convert hden using 1; linear_combination (1 - Complex.I ^ 2) * Complex.I_sq),
    Complex.ofReal_one, Complex.one_cpow]
  linear_combination (3 + ε) / 4 * (-Complex.I ^ 3 + Complex.I ^ 2 + Complex.I - 5) * Complex.I_sq

/-- The saddle points of the truncated tetrahedron with right angles at two opposite edges, whose
other angles are `0`. -/
theorem murakamiYanoRoot_two_right (ε : ℤˣ) :
    murakamiYanoRoot ε ![0, 0, Real.pi / 2, 0, 0, Real.pi / 2] = (Complex.I - ε * √3) / 2 := by
  have hd : (edgeGram fun e => Real.pi - ![0, 0, Real.pi / 2, 0, 0, Real.pi / 2] e).det =
      -√3 ^ 2 := by
    rw [Real.sq_sqrt zero_le_three]
    simp [edgeGram, Real.cos_pi_sub, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  have he : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  simp only [murakamiYanoRoot, hd, cpow_half (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3)),
    Fin.prod_univ_six, Matrix.cons_val, he]
  simp
  have hden : 1 + Complex.I + Complex.I + Complex.I + Complex.I + -1 ≠ 0 := fun h => by
    have := congrArg Complex.im h
    norm_num at this
  rw [div_eq_div_iff hden two_ne_zero]
  linear_combination -4 * Complex.I_sq

end Published.SixJ.Sanity
