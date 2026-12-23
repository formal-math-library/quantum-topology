/-
Tests for the axis and the greater fixed point of a hyperbolic matrix.
-/
import Canon.Published2.HyperbolicAxis
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the axis of a hyperbolic matrix

The axis consists of the points that the matrix moves least.  The greater fixed point is the
greatest real root of the fixed-point polynomial and the right end of the axis.

Examples are a diagonal matrix, whose axis is the imaginary axis, and the matrix with the rows
`(2, 1)` and `(1, 1)`, whose greater fixed point is the golden ratio.  A rotation has no axis.
-/

namespace Published2.HyperbolicAxis.Sanity

open UpperHalfPlane Matrix

variable {g : GL (Fin 2) ℝ} {z : ℍ}

/-- The left side of the equation of the axis measures how far a point is moved. -/
theorem cosh_dist_smul (hg : 0 < g.val.det) (z : ℍ) :
    Real.cosh (dist z (g • z)) = 1 + (((g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1) /
      z.im) ^ 2 + g.val.discr) / (2 * g.val.det) := by
  have hd : denom g z ≠ 0 := denom_ne_zero g z
  have hn : Complex.normSq (denom g z) ≠ 0 := (Complex.normSq_pos.2 hd).ne'
  have hy : z.im ≠ 0 := z.im_pos.ne'
  have h1 : (z : ℂ) - num g z / denom g z = (z * denom g z - num g z) / denom g z := by
    field_simp
  have h2 : Complex.normSq (z * denom g z - num g z) =
      (g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1) ^ 2 + z.im ^ 2 * g.val.discr := by
    simp only [num, denom, Complex.normSq_apply, discr_fin_two, trace_fin_two, det_fin_two]
    simp
    ring
  have h3 : |g.det.val| = g.val.det := abs_of_pos hg
  rw [cosh_dist, im_smul_eq_div_normSq, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    coe_smul_of_det_pos hg, h1, map_div₀, h2, h3]
  field_simp

/-- A hyperbolic matrix has a non-empty axis. -/
theorem axis_nonempty (h : g.IsHyperbolic) : (axis g).Nonempty := by
  have h' : 0 < g.val.discr := h
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 - g 0 0 ≠ 0 := by
      intro hd
      rw [discr_fin_two, trace_fin_two, det_fin_two, hc] at h'
      nlinarith
    refine ⟨⟨⟨g 0 1 / (g 1 1 - g 0 0), 1⟩, one_pos⟩, ?_⟩
    change g 1 0 * _ + (g 1 1 - g 0 0) * (g 0 1 / (g 1 1 - g 0 0)) - g 0 1 = 0
    rw [hc, mul_div_cancel₀ _ hd]
    ring
  · refine ⟨⟨⟨(g 0 0 - g 1 1) / (2 * g 1 0), √g.val.discr / (2 * |g 1 0|)⟩,
      div_pos (Real.sqrt_pos.2 h') (by positivity)⟩, ?_⟩
    change g 1 0 * Complex.normSq ⟨_, _⟩ + (g 1 1 - g 0 0) *
      ((g 0 0 - g 1 1) / (2 * g 1 0)) - g 0 1 = 0
    rw [Complex.normSq_mk]
    have h2 : √g.val.discr / (2 * |g 1 0|) * (√g.val.discr / (2 * |g 1 0|)) =
        g.val.discr / (4 * g 1 0 ^ 2) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt h'.le, ← sq_abs (g 1 0)]
      ring
    rw [h2, discr_fin_two, trace_fin_two, det_fin_two]
    field_simp
    ring

/-- The axis of a hyperbolic matrix consists of the points that it moves least. -/
theorem mem_axis_iff (hg : 0 < g.val.det) (h : g.IsHyperbolic) :
    z ∈ axis g ↔ ∀ w : ℍ, dist z (g • z) ≤ dist w (g • w) := by
  have hle : ∀ z w : ℍ, dist z (g • z) ≤ dist w (g • w) ↔
      ((g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1) / z.im) ^ 2 ≤
        ((g 1 0 * Complex.normSq w + (g 1 1 - g 0 0) * w.re - g 0 1) / w.im) ^ 2 := fun z w => by
    rw [← abs_of_nonneg (dist_nonneg (x := z)), ← abs_of_nonneg (dist_nonneg (x := w)),
      ← Real.cosh_le_cosh, cosh_dist_smul hg, cosh_dist_smul hg, add_le_add_iff_left,
      div_le_div_iff_of_pos_right (by positivity), add_le_add_iff_right]
  simp only [hle]
  constructor
  · intro hz w
    rw [show g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1 = 0 from hz, zero_div,
      zero_pow two_ne_zero]
    exact sq_nonneg _
  · intro hz
    obtain ⟨w, hw⟩ := axis_nonempty h
    have h1 := hz w
    rw [show g 1 0 * Complex.normSq w + (g 1 1 - g 0 0) * w.re - g 0 1 = 0 from hw, zero_div,
      zero_pow two_ne_zero] at h1
    exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1.antisymm (sq_nonneg _)))).resolve_right
      z.im_pos.ne'

/-- Example: the axis of the diagonal matrix with the entries `2` and `1` is the imaginary axis. -/
theorem axis_diagonal :
    axis (.mkOfDetNeZero !![2, 0; 0, 1] (by simp)) = {z | z.re = 0} := by
  ext z
  change (0 : ℝ) * Complex.normSq z + (1 - 2) * z.re - 0 = 0 ↔ z.re = 0
  constructor <;> intro h <;> linarith

/-- Example: the highest point of the axis of the matrix with the rows `(2, 1)` and `(1, 1)`. -/
theorem mem_axis_cat : (⟨⟨1 / 2, √5 / 2⟩, by positivity⟩ : ℍ) ∈
    axis (.mkOfDetNeZero !![2, 1; 1, 1] (by norm_num)) := by
  change (1 : ℝ) * (1 / 2 * (1 / 2) + √5 / 2 * (√5 / 2)) + (1 - 2) * (1 / 2) - 1 = 0
  linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Example: a quarter turn about `i`, which is elliptic, has no axis. -/
theorem axis_rotation : axis (.mkOfDetNeZero !![0, -1; 1, 0] (by simp)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h : (1 : ℝ) * Complex.normSq z + (0 - 0) * z.re - -1 = 0 := hz
  linarith [Complex.normSq_nonneg z]

/-! ### The greater fixed point -/

/-- The fixed-point polynomial with its roots separated. -/
private theorem quadratic_eq (h : g.IsHyperbolic) (hc : g 1 0 ≠ 0) (x y : ℝ) :
    g 1 0 * (x ^ 2 + y ^ 2) + (g 1 1 - g 0 0) * x - g 0 1 =
      g 1 0 * ((x - (g 0 0 - g 1 1) / (2 * g 1 0)) ^ 2 + y ^ 2 -
        (√g.val.discr / (2 * |g 1 0|)) ^ 2) := by
  rw [div_pow √_, mul_pow, sq_abs, Real.sq_sqrt (le_of_lt h), discr_fin_two, trace_fin_two,
    det_fin_two]
  field_simp
  ring

/-- The greater fixed point is the greatest real root of the fixed-point polynomial. -/
theorem isGreatest_greaterFixedPoint (h : g.IsHyperbolic) (hc : g 1 0 ≠ 0) :
    IsGreatest {x : ℝ | g.fixpointPolynomial.eval x = 0} (greaterFixedPoint g) := by
  have he : ∀ x : ℝ, g.fixpointPolynomial.eval x = 0 ↔
      (x - (g 0 0 - g 1 1) / (2 * g 1 0)) ^ 2 = (√g.val.discr / (2 * |g 1 0|)) ^ 2 := fun x => by
    have h1 := quadratic_eq h hc x 0
    rw [zero_pow two_ne_zero, add_zero, add_zero] at h1
    simp only [GeneralLinearGroup.fixpointPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h1, mul_eq_zero, or_iff_right hc, sub_eq_zero]
  refine ⟨(he _).2 (by rw [greaterFixedPoint, add_sub_cancel_left]), fun x hx => ?_⟩
  exact sub_le_iff_le_add'.1 ((abs_le_of_sq_le_sq' ((he x).1 hx).le (by positivity)).2)

/-- The greater fixed point is the right end of the axis. -/
theorem isLUB_re_axis (h : g.IsHyperbolic) (hc : g 1 0 ≠ 0) :
    IsLUB (UpperHalfPlane.re '' axis g) (greaterFixedPoint g) := by
  have hr : 0 < √g.val.discr / (2 * |g 1 0|) := div_pos (Real.sqrt_pos.2 h) (by positivity)
  have he : ∀ z : ℍ, z ∈ axis g ↔ (z.re - (g 0 0 - g 1 1) / (2 * g 1 0)) ^ 2 + z.im ^ 2 =
      (√g.val.discr / (2 * |g 1 0|)) ^ 2 := fun z => by
    have h1 := quadratic_eq h hc z.re z.im
    change g 1 0 * (z.re * z.re + z.im * z.im) + (g 1 1 - g 0 0) * z.re - g 0 1 = 0 ↔ _
    rw [← sq, ← sq, h1, mul_eq_zero, or_iff_right hc, sub_eq_zero]
  refine ⟨?_, fun u hu => le_of_forall_lt fun x hx => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine sub_le_iff_le_add'.1 ((abs_le_of_sq_le_sq' ?_ hr.le).2)
    rw [← (he z).1 hz]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [greaterFixedPoint] at hx
    set m := (g 0 0 - g 1 1) / (2 * g 1 0)
    set r := √g.val.discr / (2 * |g 1 0|)
    obtain ⟨t, ht, htr⟩ := exists_between (max_lt hx (lt_add_of_pos_right m hr))
    have h1 : 0 < r ^ 2 - (t - m) ^ 2 := by nlinarith [(le_max_right x m).trans_lt ht]
    refine ((le_max_left x m).trans_lt ht).trans_le (hu ⟨⟨⟨t, √(r ^ 2 - (t - m) ^ 2)⟩,
      Real.sqrt_pos.2 h1⟩, (he _).2 ?_, rfl⟩)
    change (t - m) ^ 2 + √(r ^ 2 - (t - m) ^ 2) ^ 2 = r ^ 2
    rw [Real.sq_sqrt h1.le]
    ring

/-- Example: the greater fixed point of the matrix with the rows `(2, 1)` and `(1, 1)` is the golden
ratio. -/
theorem greaterFixedPoint_cat :
    greaterFixedPoint (.mkOfDetNeZero !![2, 1; 1, 1] (by norm_num)) = Real.goldenRatio := by
  have h : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).discr = 5 := by
    rw [discr_fin_two, trace_fin_two, det_fin_two]
    norm_num
  change ((2 : ℝ) - 1) / (2 * 1) + √(!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).discr / (2 * |1|) = _
  rw [h, Real.goldenRatio, abs_one]
  ring

/-- Example: the inverse matrix, with the rows `(1, -1)` and `(-1, 2)`, has the same greater fixed
point. -/
theorem greaterFixedPoint_cat_inv :
    greaterFixedPoint (.mkOfDetNeZero !![1, -1; -1, 2] (by norm_num)) = Real.goldenRatio := by
  have h : (!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ).discr = 5 := by
    rw [discr_fin_two, trace_fin_two, det_fin_two]
    norm_num
  change ((1 : ℝ) - 2) / (2 * -1) +
    √(!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ).discr / (2 * |-1|) = _
  rw [h, Real.goldenRatio, abs_neg, abs_one]
  ring

end Published2.HyperbolicAxis.Sanity
