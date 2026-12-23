import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Net
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The shell turned over its large sphere

The inversion in the sphere of radius `2 + √3` turns a height `w` of the shell into `2H - w`, for
the height `H` of the large sphere, and keeps lanes and depths. It reverses the orientation and
takes the field to the left of a curve in the plane `y = 0` to the one to the right of its image,
so to the left of the image run backwards.

## Main definitions

* `Canon.PantsShell.turn`, and `Canon.PantsShell.turnSlice` in the plane `y = 0`.

## Main results

* `Canon.PantsShell.turn_chart`, `Canon.PantsShell.not_preservesOrientationAt_turn`
* `Canon.PantsShell.fderiv_turn_planeFraming`.
-/

noncomputable section

open Set Function
open scoped ContDiff RealInnerProductSpace

namespace Canon.PantsShell

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The inversion in the large sphere of the shell. -/
def turn : E3 → E3 := EuclideanGeometry.inversion 0 (2 + √3)

theorem turn_apply (y : E3) : turn y = ((2 + √3) ^ 2 / ‖y‖ ^ 2) • y := by
  simp [turn, EuclideanGeometry.inversion, div_pow]

theorem two_add_sqrt_three_pos : (0 : ℝ) < 2 + √3 := by positivity

theorem exp_sphereHeight : Real.exp sphereHeight = 2 + √3 :=
  Real.exp_log two_add_sqrt_three_pos

theorem exp_neg_sphereHeight : Real.exp (-sphereHeight) = 2 - √3 := by
  rw [Real.exp_neg, exp_sphereHeight, inv_eq_one_div, div_eq_iff two_add_sqrt_three_pos.ne']
  linear_combination sqrt_three_sq

theorem turn_turn (y : E3) : turn (turn y) = y :=
  EuclideanGeometry.inversion_inversion _ two_add_sqrt_three_pos.ne' y

theorem injective_turn : Injective turn :=
  LeftInverse.injective turn_turn

theorem turn_eq_zero {y : E3} : turn y = 0 ↔ y = 0 :=
  EuclideanGeometry.inversion_eq_center two_add_sqrt_three_pos.ne'

theorem norm_turn (y : E3) : ‖turn y‖ = (2 + √3) ^ 2 / ‖y‖ := by
  simpa [turn] using EuclideanGeometry.dist_inversion_center (0 : E3) y (2 + √3)

theorem turn_one (y : E3) (h : y 1 = 0) : turn y 1 = 0 := by
  simp [turn_apply, h]

theorem turn_two_pos {y : E3} (h : 0 < y 2) : 0 < turn y 2 := by
  have hy : y ≠ 0 := fun e ↦ by simp [e] at h
  have := two_add_sqrt_three_pos
  have := norm_pos_iff.2 hy
  rw [turn_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

theorem turn_two_nonpos {y : E3} (h : turn y 2 ≤ 0) : y 2 ≤ 0 :=
  not_lt.1 fun h' ↦ h.not_gt (turn_two_pos h')

theorem turn_smul {a : ℝ} (ha : a ≠ 0) (y : E3) : turn (a • y) = a⁻¹ • turn y := by
  rw [turn_apply, turn_apply, norm_smul, smul_smul, smul_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  field_simp

/-- The heights are turned about that of the large sphere. -/
theorem turn_chart (z : E3) : turn (chart z) = chart !₂[z 0, 2 * sphereHeight - z 1, z 2] := by
  rw [turn_apply, norm_chart, ← exp_sphereHeight, chart, chart, smul_smul]
  simp only [laneSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.exp_sub]
  congr 1
  rw [two_mul, Real.exp_add]
  field_simp

/-- The inversion in the plane `y = 0`. -/
def turnSlice (q : ℂ) : ℂ := (2 + √3 : ℝ) ^ 2 / starRingEnd ℂ q

theorem turn_slicePoint (q : ℂ) : turn (slicePoint q) = slicePoint (turnSlice q) := by
  rw [turn_apply, norm_slicePoint, ← Complex.normSq_eq_norm_sq, turnSlice]
  ext i
  fin_cases i <;>
    simp [Complex.div_re, Complex.div_im, Complex.normSq_conj, sq] <;> ring

theorem contDiffAt_turn {y : E3} (h : y ≠ 0) : ContDiffAt ℝ ∞ turn y :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id h

theorem hasFDerivAt_turn {y : E3} (h : y ≠ 0) :
    HasFDerivAt turn (((2 + √3) / ‖y‖) ^ 2 • ((ℝ ∙ y)ᗮ.reflection : E3 →L[ℝ] E3)) y := by
  simpa [turn] using EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E3)) (R := 2 + √3) h

theorem det_fderiv_turn_neg {y : E3} (h : y ≠ 0) :
    LinearMap.det (fderiv ℝ turn y).toLinearMap < 0 := by
  rw [(hasFDerivAt_turn h).fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    show LinearMap.det ((ℝ ∙ y)ᗮ.reflection : E3 →L[ℝ] E3).toLinearMap =
      LinearMap.det (ℝ ∙ y)ᗮ.reflection.toLinearMap from rfl,
    Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton h, pow_one,
    mul_neg_one, neg_lt_zero]
  have := norm_pos_iff.2 h
  have := two_add_sqrt_three_pos
  positivity

theorem not_preservesOrientationAt_turn {y : E3} (h : y ≠ 0) :
    ¬ PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) turn y := fun e ↦ by
  have h' := (preservesOrientation_self_iff_det_pos _ _).1 e
  rw [Skein.Closure.differential_eq_fderiv] at h'
  exact (det_fderiv_turn_neg h).not_gt h'

/-- In the plane the field to the left of a vector goes to the field to the right of its image. -/
theorem fderiv_turn_planeFraming {y : E3} (h : y ≠ 0) (h1 : y 1 = 0) (v : E3) :
    fderiv ℝ turn y (planeFraming v) = -planeFraming (fderiv ℝ turn y v) := by
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 2 ^ 2 := by rw [norm_sq, h1]; ring
  have hne : y 0 ^ 2 + y 2 ^ 2 ≠ 0 := hn ▸ pow_ne_zero _ (norm_ne_zero_iff.2 h)
  rw [(hasFDerivAt_turn h).fderiv]
  simp only [smul_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;>
    simp [planeFraming, PiLp.inner_apply, Fin.sum_univ_three, h1, hn] <;> field_simp <;>
    first | exact Or.inl (by ring) | ring

end Canon.PantsShell

end
