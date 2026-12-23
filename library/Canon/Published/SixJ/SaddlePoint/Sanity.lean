import Canon.Published.SixJ.EuclideanTetrahedron.Sanity
import Canon.Published.SixJ.SaddlePoint
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The saddle point of Racah's sum: values and first properties

The roots of the saddle point polynomial are the critical points of the exponent in Stirling's
approximation of Racah's sum. The discriminant is `-2` times the Cayley–Menger determinant, so that
a Euclidean tetrahedron has exactly one saddle point in the upper half plane.
-/

namespace Published.SixJ.Sanity

open Polynomial Complex

/-- The polynomial is quadratic, with these coefficients. -/
theorem saddlePolynomial_eq {R : Type*} [CommRing R] (l : Fin 6 → R) :
    saddlePolynomial l =
      C (faceSum l 0 * faceSum l 1 + faceSum l 0 * faceSum l 2 + faceSum l 0 * faceSum l 3 +
          faceSum l 1 * faceSum l 2 + faceSum l 1 * faceSum l 3 + faceSum l 2 * faceSum l 3 -
          (quadSum l 0 * quadSum l 1 + quadSum l 0 * quadSum l 2 + quadSum l 1 * quadSum l 2)) *
          X ^ 2 +
        C (quadSum l 0 * quadSum l 1 * quadSum l 2 -
          (faceSum l 0 * faceSum l 1 * faceSum l 2 + faceSum l 0 * faceSum l 1 * faceSum l 3 +
            faceSum l 0 * faceSum l 2 * faceSum l 3 + faceSum l 1 * faceSum l 2 * faceSum l 3)) *
          X +
        C (faceSum l 0 * faceSum l 1 * faceSum l 2 * faceSum l 3) := by
  simp [saddlePolynomial, faceSum, quadSum, Fin.prod_univ_four, Fin.prod_univ_three]
  ring

/-- The polynomial of the regular tetrahedron with the edge length `1` is `6 z² - 44 z + 81`. -/
theorem saddlePolynomial_regular :
    saddlePolynomial (fun _ => (1 : ℤ)) = C 6 * X ^ 2 + C (-44) * X + C 81 := by
  rw [saddlePolynomial_eq]
  simp only [faceSum, quadSum, Matrix.cons_val]
  norm_num

/-- The value at a face sum. -/
theorem eval_saddlePolynomial_faceSum {R : Type*} [CommRing R] (l : Fin 6 → R) (a : Fin 4) :
    (saddlePolynomial l).eval (faceSum l a) =
      faceSum l a * ∏ b, (quadSum l b - faceSum l a) := by
  simp [saddlePolynomial, eval_prod, Finset.prod_eq_zero (Finset.mem_univ a)]

/-- The discriminant is `-2` times the Cayley–Menger determinant. -/
theorem discrim_saddlePolynomial {R : Type*} [CommRing R] (l : Fin 6 → R) :
    discrim ((saddlePolynomial l).coeff 2) ((saddlePolynomial l).coeff 1)
      ((saddlePolynomial l).coeff 0) = -2 * cayleyMengerDet l := by
  rw [saddlePolynomial_eq, cayleyMengerDet_eq]
  simp only [discrim, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [faceSum, quadSum]
  ring

/-- **The saddle point is the critical point of the exponent of Racah's sum** in the upper half
plane: there the derivative of
`w log w - ∑ (w - T) log (w - T) - ∑ (Q - w) log (Q - w) + π √-1 w` is a multiple of `2 π √-1`. -/
theorem exp_deriv_eq_one_iff (l : Fin 6 → ℝ) {z : ℂ} (hz : 0 < z.im) :
    exp (deriv (fun w => w * log w - ∑ a, (w - faceSum l a) * log (w - faceSum l a) -
        ∑ b, (quadSum l b - w) * log (quadSum l b - w) + Real.pi * I * w) z) = 1 ↔
      IsSaddlePoint l z := by
  have hs {w : ℂ} (hw : w.im ≠ 0) : HasDerivAt (fun u => u * log u) (log w + 1) w := by
    have h0 : w ≠ 0 := fun h => hw (by simp [h])
    refine ((hasDerivAt_id w).mul (hasDerivAt_log (mem_slitPlane_iff.2 (.inr hw)))).congr_deriv ?_
    simp [h0]
  have hT (a : Fin 4) : (z - (faceSum l a : ℝ)).im ≠ 0 := by simpa using hz.ne'
  have hQ (b : Fin 3) : ((quadSum l b : ℝ) - z).im ≠ 0 := by simpa using hz.ne'
  have hne {w : ℂ} (hw : w.im ≠ 0) : w ≠ 0 := fun h => hw (by simp [h])
  have h := (((hs hz.ne').sub (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (hs (hT a)).comp_sub_const z _)).sub (HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hs (hQ b)).comp_const_sub _ z)).add ((hasDerivAt_id z).const_mul (Real.pi * I))
  have h1 : log z + 1 - ∑ a, (log (z - (faceSum l a : ℝ)) + 1) -
      ∑ b, -(log ((quadSum l b : ℝ) - z) + 1) + Real.pi * I * 1 =
        Real.pi * I + log z + ∑ b, log ((quadSum l b : ℝ) - z) -
          ∑ a, log (z - (faceSum l a : ℝ)) := by
    simp [Finset.sum_add_distrib]
    ring
  have h2 : exp (deriv (fun w => w * log w - ∑ a, (w - faceSum l a) * log (w - faceSum l a) -
        ∑ b, (quadSum l b - w) * log (quadSum l b - w) + Real.pi * I * w) z) =
      -(z * ∏ b, ((quadSum l b : ℝ) - z)) / ∏ a, (z - (faceSum l a : ℝ)) := by
    refine (congrArg exp h.deriv).trans ?_
    rw [h1, exp_sub, exp_add, exp_add, exp_pi_mul_I, exp_log (hne hz.ne'), exp_sum, exp_sum,
      Finset.prod_congr rfl fun b _ => exp_log (hne (hQ b)),
      Finset.prod_congr rfl fun a _ => exp_log (hne (hT a))]
    ring
  rw [h2, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun a _ => hne (hT a)), IsSaddlePoint,
    saddlePolynomial]
  simp only [map_add, map_mul, map_prod, map_sub, aeval_X, aeval_C, coe_algebraMap, hz, and_true]
  rw [neg_eq_iff_add_eq_zero, add_comm]

/-- A real quadratic equation with negative discriminant has one root in the upper half plane. -/
private theorem existsUnique_root {a b c : ℝ} (h : discrim a b c < 0) :
    ∃! z : ℂ, a * z ^ 2 + b * z + c = 0 ∧ 0 < z.im := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [discrim, mul_zero, zero_mul, sub_zero] at h
    exact absurd h (not_lt.2 (sq_nonneg b))
  have key (z : ℂ) (hz : 0 < z.im) : a * z ^ 2 + b * z + c = 0 ↔
      z.re = -b / (2 * a) ∧ z.im ^ 2 = -discrim a b c / (2 * a) ^ 2 := by
    rw [Complex.ext_iff, eq_div_iff (by simpa), eq_div_iff (by positivity), discrim]
    simp only [sq, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im, add_im,
      add_zero, zero_re, zero_im]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : z.re * (2 * a) = -b := mul_right_cancel₀ hz.ne' (by linarith)
      exact ⟨h3, by linear_combination -4 * a * h1 + (z.re * (2 * a) + b) * h3⟩
    · rintro ⟨h1, h2⟩
      refine ⟨mul_left_cancel₀ (mul_ne_zero four_ne_zero ha) ?_, ?_⟩
      · linear_combination -h2 + (z.re * (2 * a) + b) * h1
      · linear_combination z.im * h1
  have hd : 0 < -discrim a b c / (2 * a) ^ 2 := div_pos (neg_pos.2 h) (by positivity)
  refine ⟨⟨-b / (2 * a), √(-discrim a b c / (2 * a) ^ 2)⟩, ⟨(key _ ?_).2 ⟨rfl, ?_⟩, ?_⟩, ?_⟩
  · exact Real.sqrt_pos.2 hd
  · exact Real.sq_sqrt hd.le
  · exact Real.sqrt_pos.2 hd
  · rintro z ⟨hz, h0⟩
    obtain ⟨h1, h2⟩ := (key z h0).1 hz
    exact Complex.ext h1 (by rw [← h2, Real.sqrt_sq h0.le])

/-- A Euclidean tetrahedron has exactly one saddle point. -/
theorem existsUnique_isSaddlePoint {l : Fin 6 → ℝ} (h : IsEuclidean l) :
    ∃! z, IsSaddlePoint l z := by
  have hd : discrim ((saddlePolynomial l).coeff 2) ((saddlePolynomial l).coeff 1)
      ((saddlePolynomial l).coeff 0) < 0 := by
    obtain ⟨p, hp, hv⟩ := h
    have := cayleyMengerDet_eq_volume_sq p
    rw [discrim_saddlePolynomial, ← funext hp, this]
    nlinarith [sq_pos_of_pos hv]
  refine (existsUnique_congr fun z => ?_).1 (existsUnique_root hd)
  rw [IsSaddlePoint, saddlePolynomial_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp

/-- The saddle point of the regular tetrahedron with the edge length `1` is `(22 + √-2) / 6`. -/
theorem isSaddlePoint_regular : IsSaddlePoint (fun _ => 1) ⟨22 / 6, √2 / 6⟩ := by
  refine ⟨?_, by positivity⟩
  have h : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [saddlePolynomial_eq]
  simp only [faceSum, quadSum, Matrix.cons_val]
  simp [Complex.ext_iff, sq]
  constructor
  · linear_combination -h / 6
  · ring

/-- The sides and diagonals of a rectangle, which lie in a plane, have no saddle point. -/
theorem not_isSaddlePoint_rectangle (z : ℂ) : ¬ IsSaddlePoint ![4, 5, 3, 4, 5, 3] z := by
  rintro ⟨h, hz⟩
  rw [saddlePolynomial_eq] at h
  simp only [faceSum, quadSum, Matrix.cons_val] at h
  norm_num at h
  have h1 : (10 * z - 144) ^ 2 = 0 := by linear_combination h
  have h2 := congrArg Complex.im (pow_eq_zero_iff two_ne_zero |>.1 h1)
  simp at h2
  exact hz.ne' h2

end Published.SixJ.Sanity
