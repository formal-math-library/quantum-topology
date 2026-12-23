import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Coordinates along the rays of a ball

Space maps onto a punctured round ball less one radius by inverse stereographic projection in the
horizontal coordinates and the logistic function of the height along the rays, positively
oriented, with the vertical lines along the rays.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Space over the unit ball less the radius below its centre: the direction by inverse
stereographic projection, the distance by the logistic function of the height. -/
def radialModel (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sigmoid (q 2) * (1 + q 0 ^ 2 + q 1 ^ 2)⁻¹) •
    !₂[2 * q 0, 2 * q 1, 1 - q 0 ^ 2 - q 1 ^ 2]

/-- The stereographic coordinates of the direction of a point. -/
def radialShadow (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨y 0 / (‖y‖ + y 2), y 1 / (‖y‖ + y 2)⟩

/-- The height in the radial coordinates of a point of the unit ball. -/
def radialHeight (y : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.log (‖y‖ / (1 - ‖y‖))

/-- The model is smooth. -/
lemma contDiff_radialModel : ContDiff ℝ ∞ radialModel := by
  refine contDiff_euclidean.2 fun i => ?_
  have hs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      Real.sigmoid (q 2) * (1 + q 0 ^ 2 + q 1 ^ 2)⁻¹ :=
    ((contDiff_sigmoid.of_le le_top).comp (by fun_prop)).mul
      ((show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => 1 + q 0 ^ 2 + q 1 ^ 2 by
        fun_prop).inv fun q => by positivity)
  fin_cases i <;> simp [radialModel] <;> exact hs.mul (by fun_prop)

/-- The distance from the centre in the model. -/
lemma norm_radialModel (q : EuclideanSpace ℝ (Fin 3)) :
    ‖radialModel q‖ = Real.sigmoid (q 2) := by
  have hD : (0 : ℝ) < 1 + q 0 ^ 2 + q 1 ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sigmoid_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp [radialModel, Fin.sum_univ_three]
  field_simp
  ring

/-- A point in radial coordinates determines them. -/
lemma planePointAt_radialModel (q : EuclideanSpace ℝ (Fin 3)) :
    planePointAt (radialShadow (radialModel q)) (radialHeight (radialModel q)) = q := by
  have hD : (0 : ℝ) < 1 + q 0 ^ 2 + q 1 ^ 2 := by positivity
  have hs := Real.sigmoid_pos (q 2)
  ext i
  fin_cases i <;> simp [planePointAt, radialShadow, radialHeight, norm_radialModel]
  · simp [radialModel]
    field_simp
    ring
  · simp [radialModel]
    field_simp
    ring
  · rw [Real.sigmoid_def]
    field_simp
    simp [Real.exp_neg]

/-- The model is injective. -/
lemma injective_radialModel : Injective radialModel := fun p q h => by
  rw [← planePointAt_radialModel p, h, planePointAt_radialModel]

/-- A point of the punctured ball off the radius below the centre has radial coordinates. -/
lemma radialModel_planePointAt {y : EuclideanSpace ℝ (Fin 3)} (h1 : ‖y‖ < 1)
    (hw : 0 < ‖y‖ + y 2) :
    radialModel (planePointAt (radialShadow y) (radialHeight y)) = y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 fun h => by simp [h] at hw
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]
  have hσ : Real.sigmoid (radialHeight y) = ‖y‖ := by
    rw [radialHeight, Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hn (by linarith))]
    field_simp
    ring
  have hD : 1 + (y 0 / (‖y‖ + y 2)) ^ 2 + (y 1 / (‖y‖ + y 2)) ^ 2 = 2 * ‖y‖ / (‖y‖ + y 2) := by
    field_simp
    linear_combination -hsq
  ext i
  fin_cases i <;> simp [radialModel, planePointAt, radialShadow, hσ, hD]
  · field_simp
  · field_simp
  · field_simp
    linear_combination hsq

/-- The shadow is smooth off the radius below the centre. -/
lemma contDiff_radialShadow {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : ContDiff ℝ ∞ y)
    (hw : ∀ t, 0 < ‖y t‖ + y t 2) : ContDiff ℝ ∞ fun t => radialShadow (y t) := by
  have hn : ContDiff ℝ ∞ fun t => ‖y t‖ :=
    hy.norm ℝ fun t h => by simpa [h] using hw t
  have hi : ContDiff ℝ ∞ fun t => (‖y t‖ + y t 2)⁻¹ :=
    (hn.add ((contDiff_euclidean.1 hy) 2)).inv fun t => (hw t).ne'
  have : (fun t => radialShadow (y t)) = fun t =>
      ((y t 0 * (‖y t‖ + y t 2)⁻¹ : ℝ) : ℂ) +
        ((y t 1 * (‖y t‖ + y t 2)⁻¹ : ℝ) : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;>
      simp only [radialShadow, div_eq_mul_inv, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (((contDiff_euclidean.1 hy) 0).mul hi)).add
    ((Complex.ofRealCLM.contDiff.comp (((contDiff_euclidean.1 hy) 1).mul hi)).mul contDiff_const)

/-- The height is smooth in the punctured ball. -/
lemma contDiff_radialHeight {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : ContDiff ℝ ∞ y)
    (h0 : ∀ t, y t ≠ 0) (h1 : ∀ t, ‖y t‖ < 1) : ContDiff ℝ ∞ fun t => radialHeight (y t) :=
  ((hy.norm ℝ h0).div (contDiff_const.sub (hy.norm ℝ h0)) fun t => (sub_pos.2 (h1 t)).ne').log
    fun t => (div_pos (norm_pos_iff.2 (h0 t)) (sub_pos.2 (h1 t))).ne'

/-- The derivative of the model has positive determinant and carries the vertical along the
ray. -/
lemma hasFDerivAt_radialModel (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt radialModel T q ∧ 0 < LinearMap.det T.toLinearMap ∧
      T vertical = (1 - Real.sigmoid (q 2)) • radialModel q := by
  set T := fderiv ℝ radialModel q
  have hT : HasFDerivAt radialModel T q :=
    (contDiff_radialModel.differentiable (by simp) q).hasFDerivAt
  set D : ℝ := 1 + q 0 ^ 2 + q 1 ^ 2 with hDdef
  have hD0 : D ≠ 0 := by positivity
  set σ := Real.sigmoid (q 2) with hσdef
  have hT' : ∀ v, T v = !₂[
      σ * (1 - σ) * v 2 * D⁻¹ * (2 * q 0) +
        σ * (2 * v 0 * D⁻¹ - 2 * q 0 * (2 * q 0 * v 0 + 2 * q 1 * v 1) / D ^ 2),
      σ * (1 - σ) * v 2 * D⁻¹ * (2 * q 1) +
        σ * (2 * v 1 * D⁻¹ - 2 * q 1 * (2 * q 0 * v 0 + 2 * q 1 * v 1) / D ^ 2),
      σ * (1 - σ) * v 2 * D⁻¹ * (1 - q 0 ^ 2 - q 1 ^ 2) +
        σ * (-(2 * q 0 * v 0 + 2 * q 1 * v 1) * D⁻¹ -
          (1 - q 0 ^ 2 - q 1 ^ 2) * (2 * q 0 * v 0 + 2 * q 1 * v 1) / D ^ 2)] := by
    intro v
    have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hx : ∀ j, HasDerivAt (fun t : ℝ => q j + t * v j) (v j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (q j)
    have hs := (Real.hasDerivAt_sigmoid (q 2 + 0 * v 2)).comp 0 (hx 2)
    have hi := (((hx 0).fun_pow 2).const_add 1 |>.fun_add ((hx 1).fun_pow 2)).fun_inv
      (by simp [← hDdef, hD0])
    have hm := hs.fun_mul hi
    have hT0 : HasFDerivAt radialModel T (q + (0 : ℝ) • v) := by simpa using hT
    have hcomp := hT0.comp_hasDerivAt (0 : ℝ) hl
    have hproj : ∀ i, HasDerivAt (fun t : ℝ => radialModel (q + t • v) i) (T v i) 0 := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hcomp
    ext i
    fin_cases i
    · refine (hproj 0).unique ((hm.fun_mul ((hx 0).const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [radialModel]) |>.congr_deriv ?_)
      simp [← hDdef, ← hσdef]
      field_simp
      ring
    · refine (hproj 1).unique ((hm.fun_mul ((hx 1).const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [radialModel]) |>.congr_deriv ?_)
      simp [← hDdef, ← hσdef]
      field_simp
      ring
    · refine (hproj 2).unique ((hm.fun_mul ((((hx 0).fun_pow 2).const_sub 1).fun_sub
          ((hx 1).fun_pow 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [radialModel]) |>.congr_deriv ?_)
      simp [← hDdef, ← hσdef]
      field_simp
      ring
  have h0 := Real.sigmoid_pos (q 2)
  have h1 := Real.sigmoid_lt_one (q 2)
  refine ⟨T, hT, ?_, ?_⟩
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    refine lt_of_lt_of_eq (b := 4 * σ ^ 3 * (1 - σ) / D ^ 2) ?_ ?_
    · have : 0 < 1 - σ := sub_pos.2 h1
      positivity
    · simp [LinearMap.toMatrix_apply, hT']
      field_simp
      rw [hDdef]
      ring
  · rw [hT']
    ext i
    fin_cases i <;> simp [vertical, radialModel, ← hDdef, ← hσdef] <;> ring

end Canon.Skein
