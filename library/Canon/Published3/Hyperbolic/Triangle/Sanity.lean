import Canon.Lemmas.Links3.Hyperbolic.Triangle
import Canon.Published3.Hyperbolic.Triangle
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Tests for the angles, the Gram determinant and the area of a hyperbolic triangle
-/

noncomputable section

namespace Published3.HyperbolicTriangle

open Real UpperHalfPlane
open scoped MatrixGroups

/-! ### The angle in the upper half-plane -/

/-- The point at the height `exp t` over `0` in the upper half-plane. -/
def axisPoint (t : ℝ) : ℍ :=
  ⟨⟨0, exp t⟩, exp_pos t⟩

/-- The rotation of the upper half-plane by the angle `φ` around the point `i`. -/
def rotation (φ : ℝ) : SL(2, ℝ) :=
  ⟨!![cos (φ / 2), sin (φ / 2); -sin (φ / 2), cos (φ / 2)], by
    rw [Matrix.det_fin_two_of]; linear_combination cos_sq_add_sin_sq (φ / 2)⟩

theorem cosh_dist_rotation (s t φ : ℝ) :
    cosh (dist (axisPoint s) (rotation φ • axisPoint t)) =
      cosh s * cosh t - sinh s * sinh t * cos φ := by
  set g : GL (Fin 2) ℝ := (rotation φ).toGL with hg
  have hD : denom g (axisPoint t) ≠ 0 := denom_ne_zero _ _
  have hw : ((rotation φ • axisPoint t : ℍ) : ℂ) = num g (axisPoint t) / denom g (axisPoint t) := by
    rw [coe_specialLinearGroup_apply]
    simp [num, denom, hg]
  have him : (rotation φ • axisPoint t : ℍ).im =
      (axisPoint t).im / Complex.normSq (denom g (axisPoint t)) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq g (axisPoint t)
    have hdet : |g.det.val| = 1 := by simp [hg]
    rw [hdet, one_mul] at h
    exact h
  have hN : 0 < Complex.normSq (denom g (axisPoint t)) := Complex.normSq_pos.2 hD
  rw [cosh_dist, Complex.dist_eq, Complex.sq_norm, hw, him, sub_div' hD, Complex.normSq_div]
  have e1 : Complex.normSq ((axisPoint s : ℍ) * denom g (axisPoint t) - num g (axisPoint t)) =
      sin (φ / 2) ^ 2 * (1 - exp s * exp t) ^ 2 + cos (φ / 2) ^ 2 * (exp t - exp s) ^ 2 := by
    have h00 : g 0 0 = cos (φ / 2) := rfl
    have h01 : g 0 1 = sin (φ / 2) := rfl
    have h10 : g 1 0 = -sin (φ / 2) := rfl
    have h11 : g 1 1 = cos (φ / 2) := rfl
    generalize cos (φ / 2) = C at h00 h11 ⊢
    generalize sin (φ / 2) = S at h01 h10 ⊢
    simp [num, denom, h00, h01, h10, h11, axisPoint, Complex.normSq_apply]
    ring
  rw [e1]
  have hφ : cos φ = cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ φ two_ne_zero]
  have hs := exp_pos s
  have ht := exp_pos t
  rw [hφ, cosh_eq, cosh_eq, sinh_eq, sinh_eq, exp_neg, exp_neg]
  change 1 + _ / (2 * exp s * (exp t / _)) = _
  field_simp
  rw [cos_sq']
  ring

/-- The distance of a rotated point of the vertical axis from the centre `i` of the rotation. -/
theorem dist_rotation {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    dist (axisPoint 0) (rotation φ • axisPoint t) = t := by
  have h := cosh_dist_rotation 0 t φ
  rw [cosh_zero, sinh_zero, one_mul, zero_mul, zero_mul, sub_zero] at h
  exact cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 ht) h

/-- In the upper half-plane, the angle at `i` of the triangle with the other vertices on the
vertical axis and on its image under the rotation by `φ` around `i` is `φ`. -/
theorem angle_rotation {s t φ : ℝ} (hs : 0 < s) (ht : 0 < t) (h0 : 0 ≤ φ) (hφ : φ ≤ π) :
    angle (dist (axisPoint 0) (rotation 0 • axisPoint s))
      (dist (axisPoint 0) (rotation φ • axisPoint t))
      (dist (rotation 0 • axisPoint s) (rotation φ • axisPoint t)) = φ := by
  have h1 : rotation 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]
  have hs' := (sinh_pos_iff.2 hs).ne'
  have ht' := (sinh_pos_iff.2 ht).ne'
  rw [dist_rotation hs.le, dist_rotation ht.le, h1, one_smul, angle, cosh_dist_rotation]
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ (mul_ne_zero hs' ht'), arccos_cos h0 hφ]

/-- The law of cosines. -/
theorem cosh_eq_angle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : |x - y| ≤ z) (hz' : z ≤ x + y) :
    cosh z = cosh x * cosh y - sinh x * sinh y * cos (angle x y z) := by
  have hx' := (sinh_pos_iff.2 hx).ne'
  have hy' := (sinh_pos_iff.2 hy).ne'
  rw [cos_angle hx hy (gramDet_nonneg hz hz')]
  field_simp
  ring

/-- The hyperbolic theorem of Pythagoras. -/
theorem angle_eq_pi_div_two_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) :
    angle x y z = π / 2 ↔ cosh z = cosh x * cosh y := by
  have hx' := (sinh_pos_iff.2 hx).ne'
  have hy' := (sinh_pos_iff.2 hy).ne'
  rw [angle, arccos_eq_pi_div_two, div_eq_zero_iff, or_iff_left (mul_ne_zero hx' hy'), sub_eq_zero,
    eq_comm]

/-- The angle between two sides that continue each other is `π`. -/
theorem angle_straight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : angle x y (x + y) = π := by
  have hx' := (sinh_pos_iff.2 hx).ne'
  have hy' := (sinh_pos_iff.2 hy).ne'
  rw [angle, cosh_add, sub_add_cancel_left, neg_div, div_self (mul_ne_zero hx' hy'), arccos_neg_one]

/-- The angle between two sides of which one lies on the other is `0`. -/
theorem angle_folded {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : angle x (x + y) y = 0 := by
  have hx' := (sinh_pos_iff.2 hx).ne'
  have hy' := (sinh_pos_iff.2 (add_pos hx hy)).ne'
  have h : cosh x * cosh (x + y) - cosh y = sinh x * sinh (x + y) := by
    rw [cosh_add, sinh_add]
    linear_combination cosh y * cosh_sq x
  rw [angle, h, div_self (mul_ne_zero hx' hy'), arccos_one]

/-! ### The Gram matrix of three points of the upper half-plane -/

/-- The vector of the hyperboloid model that represents the point `z` of the upper half-plane. -/
def hyperboloidVector (z : ℍ) : Fin 3 → ℝ :=
  ![(z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im), (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im), z.re / z.im]

/-- The inner product of the hyperboloid model. -/
def lorentzProduct (v w : Fin 3 → ℝ) : ℝ :=
  -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2

theorem lorentzProduct_hyperboloidVector (z w : ℍ) :
    lorentzProduct (hyperboloidVector z) (hyperboloidVector w) = -cosh (dist z w) := by
  have hz := z.im_pos.ne'
  have hw := w.im_pos.ne'
  rw [cosh_dist']
  simp only [lorentzProduct, hyperboloidVector, Matrix.cons_val]
  field_simp
  ring

/-- The entries of the Gram matrix are the inner products of the vertices in the hyperboloid
model. -/
theorem gramMatrix_dist (p : Fin 3 → ℍ) :
    gramMatrix (dist (p 1) (p 2)) (dist (p 2) (p 0)) (dist (p 0) (p 1)) =
      Matrix.of fun i j => lorentzProduct (hyperboloidVector (p i)) (hyperboloidVector (p j)) := by
  ext i j
  rw [Matrix.of_apply, lorentzProduct_hyperboloidVector]
  fin_cases i <;> fin_cases j <;> simp [gramMatrix, dist_comm (p 1) (p 0), dist_comm (p 2) (p 1),
    dist_comm (p 0) (p 2)]

/-- The negative Gram determinant is the square of the determinant of the three vectors. -/
theorem gramDet_dist (p : Fin 3 → ℍ) :
    gramDet (dist (p 1) (p 2)) (dist (p 2) (p 0)) (dist (p 0) (p 1)) =
      (Matrix.of fun i => hyperboloidVector (p i)).det ^ 2 := by
  rw [gramDet, gramMatrix_dist]
  simp only [Matrix.det_fin_three, Matrix.of_apply, lorentzProduct]
  ring

/-- The Gram matrix of three equal points. -/
theorem gramMatrix_zero : gramMatrix 0 0 0 = Matrix.of fun _ _ => -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramMatrix]

/-- The negative Gram determinant in terms of the hyperbolic cosines of the sides. -/
theorem gramDet_cosh (x y z : ℝ) : gramDet x y z =
    1 + 2 * cosh x * cosh y * cosh z - (cosh x ^ 2 + cosh y ^ 2 + cosh z ^ 2) := by
  rw [gramDet_eq]
  ring

/-- The determinant vanishes when the three vertices lie on a line, and otherwise is positive. -/
theorem gramDet_pos_iff {x y z : ℝ} (hz : |x - y| ≤ z) (hz' : z ≤ x + y) :
    0 < gramDet x y z ↔ |x - y| < z ∧ z < x + y := by
  have h0 : 0 ≤ z := (abs_nonneg _).trans hz
  have h1 : cosh (x - y) ≤ cosh z := cosh_le_cosh.2 (hz.trans (le_abs_self z))
  have h2 : cosh z ≤ cosh (x + y) := cosh_le_cosh.2 (abs_le_abs hz' (by linarith))
  rw [gramDet_eq_mul, mul_pos_iff, or_iff_left (by intro h; linarith), sub_pos, sub_pos,
    cosh_lt_cosh, cosh_lt_cosh, abs_of_nonneg h0, abs_of_nonneg (h0.trans hz')]

/-! ### The area -/

/-- The area is the angle defect. -/
theorem area_eq_pi_sub {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : |x - y| ≤ z)
    (h' : z ≤ x + y) : area x y z = π - (angle x y z + angle y z x + angle z x y) := by
  have h1 := angle_add_angle_add_angle hx hy hz (gramDet_nonneg h h')
  rw [area_eq h h']
  linarith

/-- The area from the hyperbolic cosines of the sides. -/
theorem tan_area_div_two {x y z : ℝ} (h : |x - y| ≤ z) (h' : z ≤ x + y) :
    tan (area x y z / 2) =
      √(1 + 2 * cosh x * cosh y * cosh z - (cosh x ^ 2 + cosh y ^ 2 + cosh z ^ 2)) /
        (1 + cosh x + cosh y + cosh z) := by
  rw [area_eq h h', mul_div_cancel_left₀ _ two_ne_zero, tan_arctan, gramDet_cosh]

/-- The area is smaller than `π`. -/
theorem area_lt_pi {x y z : ℝ} (h : |x - y| ≤ z) (h' : z ≤ x + y) : area x y z < π := by
  rw [area_eq h h']
  linarith [arctan_lt_pi_div_two (√(gramDet x y z) / (1 + cosh x + cosh y + cosh z))]

/-- A triangle that is folded onto a side has no area. -/
theorem area_straight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : area x y (x + y) = 0 := by
  have h : |x - y| ≤ x + y := abs_le.2 ⟨by linarith, by linarith⟩
  rw [area_eq h le_rfl, gramDet_eq_mul, sub_self, mul_zero, sqrt_zero, zero_div, arctan_zero,
    mul_zero]

/-- The equilateral triangle whose side has the hyperbolic cosine `1 + √2` has the angles `π / 4`.
-/
theorem angle_equilateral :
    angle (arcosh (1 + √2)) (arcosh (1 + √2)) (arcosh (1 + √2)) = π / 4 := by
  have h2 : (√2) ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 := sqrt_nonneg 2
  have h1 : 1 ≤ 1 + √2 := by linarith
  have hp : 0 < √2 := sqrt_pos.2 two_pos
  have h : ((1 + √2) * (1 + √2) - (1 + √2)) / (sinh (arcosh (1 + √2)) * sinh (arcosh (1 + √2))) =
      √2 / 2 := by
    rw [← sq (sinh _), sinh_sq, cosh_arcosh h1, div_eq_div_iff (by nlinarith) two_ne_zero]
    linear_combination (-√2) * h2
  rw [angle, cosh_arcosh h1, h, ← cos_pi_div_four, arccos_cos (by positivity)]
  linarith [pi_pos]

/-- The equilateral triangle with the angles `π / 4` has the area `π / 4`. -/
theorem area_equilateral :
    area (arcosh (1 + √2)) (arcosh (1 + √2)) (arcosh (1 + √2)) = π / 4 := by
  rw [area, angle_equilateral, max_eq_right (by linarith [pi_pos])]
  ring

end Published3.HyperbolicTriangle

end
