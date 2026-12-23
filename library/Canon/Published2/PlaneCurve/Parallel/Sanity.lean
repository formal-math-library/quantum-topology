/-
Tests for the parallels of a plane curve.
-/
import Canon.Analysis.Calculus.PlaneCurveCurvature
import Canon.Published2.PlaneCurve.Parallel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for the parallels of a plane curve

* A point of the parallel lies at the distance `|s|` from the point of the curve, on the normal of
  the curve, and on its left for `s > 0`; the parallel at distance `0` is the curve.
* Examples: the parallel of a straight line is a parallel line; the parallel of the circle with
  radius `r`, run counterclockwise, is the concentric circle with radius `r - s`.
* The velocity of the parallel is `(1 - s κ) γ'`, with the signed curvature `κ` of the library.
* Running the curve backwards, or reversing the orientation of the plane, changes the side.
-/

namespace Published2.PlaneCurve.ParallelSanity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2)) (γ : ℝ → E)

/-! ### The place of the points -/

/-- The parallel at distance `0` is the curve. -/
theorem parallel_zero (t : ℝ) : parallel o γ 0 t = γ t := by
  simp [parallel]

/-- At a regular point the parallel is at the distance `|s|`. -/
theorem dist_parallel (s : ℝ) {t : ℝ} (h : deriv γ t ≠ 0) : dist (parallel o γ s t) (γ t) = |s| := by
  rw [parallel, dist_eq_norm, add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

/-- The points of the parallel lie on the normals of the curve. -/
theorem inner_deriv_parallel_sub (s t : ℝ) : inner ℝ (deriv γ t) (parallel o γ s t - γ t) = 0 := by
  simp [parallel, inner_smul_right]

/-- For `s > 0` the parallel lies on the left of the curve. -/
theorem areaForm_deriv_parallel_sub (s t : ℝ) :
    o.areaForm (deriv γ t) (parallel o γ s t - γ t) = s * ‖deriv γ t‖ := by
  rw [parallel, add_sub_cancel_left, map_smul, Orientation.areaForm_rightAngleRotation_right,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  by_cases h : ‖deriv γ t‖ = 0
  · simp [h]
  · field_simp

/-! ### Examples -/

attribute [local instance] Complex.finrank_real_complex_fact

/-- The parallel of a straight line is the line moved by `s` along its unit normal. -/
theorem parallel_line (p v : E) (s t : ℝ) :
    parallel o (fun t ↦ p + t • v) s t = (p + (s / ‖v‖) • o.rightAngleRotation v) + t • v := by
  have h : deriv (fun t : ℝ ↦ p + t • v) t = v := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
  rw [parallel, h]
  abel

/-- The parallel of the circle with centre `0` and radius `r > 0`, run counterclockwise, is the
concentric circle with radius `r - s`. -/
theorem parallel_circle {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    parallel Complex.orientation (fun t ↦ (r : ℂ) * Complex.exp (t * Complex.I)) s t =
      (r - s : ℝ) * Complex.exp (t * Complex.I) := by
  have h : deriv (fun t : ℝ ↦ (r : ℂ) * Complex.exp (t * Complex.I)) t =
      r * (Complex.exp (t * Complex.I) * Complex.I) := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (h₁.cexp.const_mul (r : ℂ)).deriv
  have hn : ‖(r : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)‖ = r := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [parallel, h, hn, Complex.rightAngleRotation, Complex.real_smul]
  push_cast
  field_simp
  linear_combination (s : ℂ) * Complex.I_sq

/-! ### The velocity of the parallel -/

/-- **Velocity of the parallel**: it is `(1 - s κ) γ'`, where `κ` is the signed curvature.  So the
parallel has a singular point exactly where `s` is the radius of curvature. -/
theorem hasDerivAt_parallel (s : ℝ) {t : ℝ} (h : deriv γ t ≠ 0) (h₁ : DifferentiableAt ℝ γ t)
    (h₂ : DifferentiableAt ℝ (deriv γ) t) :
    HasDerivAt (parallel o γ s) ((1 - s * ParametrizedCurve.signedCurvature o γ t) • deriv γ t)
      t := by
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hnorm : HasDerivAt (fun u ↦ ‖deriv γ u‖)
      (inner ℝ (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖) t := by
    have h₃ := h₂.hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h₃
    exact h₃.congr_deriv (by field_simp)
  have hJ : HasDerivAt (fun u ↦ o.rightAngleRotation (deriv γ u))
      (o.rightAngleRotation (deriv (deriv γ) t)) t :=
    (o.rightAngleRotation.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      h₂.hasDerivAt)
  have key := h₁.hasDerivAt.add (((hasDerivAt_const t s).div hnorm hn).smul hJ)
  refine key.congr_deriv (ext_inner_right ℝ fun w ↦ ?_)
  have e := o.inner_mul_inner_add_areaForm_mul_areaForm (deriv γ t) (deriv (deriv γ) t)
    (o.rightAngleRotation w)
  simp only [Orientation.inner_rightAngleRotation_right,
    Orientation.areaForm_rightAngleRotation_right] at e
  simp only [ParametrizedCurve.signedCurvature, inner_add_left, inner_smul_left, conj_trivial,
    Orientation.inner_rightAngleRotation_left, Pi.div_apply]
  field_simp
  linear_combination s * e

/-! ### Changing the side -/

/-- The parallel on the other side belongs to the other orientation of the plane. -/
theorem parallel_neg_orientation (s t : ℝ) : parallel (-o) γ s t = parallel o γ (-s) t := by
  rw [parallel, parallel, Orientation.rightAngleRotation_neg_orientation]
  simp [neg_div]

/-- Run backwards, the curve has its left where the right was. -/
theorem parallel_comp_neg (s t : ℝ) :
    parallel o (fun u ↦ γ (-u)) s t = parallel o γ (-s) (-t) := by
  simp [parallel, deriv_comp_neg, neg_div]

end Published2.PlaneCurve.ParallelSanity
