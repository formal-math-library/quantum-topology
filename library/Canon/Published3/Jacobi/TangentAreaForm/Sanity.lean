/-
Tests for the pull-back of the area form by the tangent directions of a family of curves.
-/
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Published3.Jacobi.TangentAreaForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Canon.Published3.Jacobi.TangentAreaForm`

* the value is that of the area form at the unit tangent vector on its two derivatives;
* a family of parabolas whose tangent vectors are `(1, u, τ)`;
* a family of helices whose tangent directions cover the sphere once, with its density;
* a curve that is moved by translations, or along itself, sweeps out no area;
* a positive dilation of space does not change the value.
-/

noncomputable section

namespace Published3.TangentAreaFormSanity

open Real Manifold

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

theorem hasDerivAt_unit {f : ℝ → Space} {f' : Space} {x : ℝ} (hf : HasDerivAt f f' x)
    (h0 : f x ≠ 0) : ∃ a : ℝ, HasDerivAt (fun w => ‖f w‖⁻¹ • f w) (‖f x‖⁻¹ • (f' + a • f x)) x := by
  have h1 : DifferentiableAt ℝ (fun w => ‖f w‖⁻¹) x :=
    (hf.differentiableAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  refine ⟨‖f x‖ * deriv (fun w => ‖f w‖⁻¹) x, (h1.hasDerivAt.smul hf).congr_deriv ?_⟩
  rw [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]

/-- Property: the value is that of the area form at the unit tangent vector, on its derivatives
along the curve and along the family. -/
theorem eq_unit_tangent {γ : ℝ → ℝ → Space} {τ u : ℝ} (h0 : deriv (γ τ) u ≠ 0)
    (h1 : DifferentiableAt ℝ (deriv (γ τ)) u) (h2 : DifferentiableAt ℝ (fun σ => deriv (γ σ) u) τ) :
    tangentAreaForm γ τ u = solidAngleForm (‖deriv (γ τ) u‖⁻¹ • deriv (γ τ) u)
      ![deriv (fun w => ‖deriv (γ τ) w‖⁻¹ • deriv (γ τ) w) u,
        deriv (fun σ => ‖deriv (γ σ) u‖⁻¹ • deriv (γ σ) u) τ] := by
  obtain ⟨a, ha⟩ := hasDerivAt_unit h1.hasDerivAt h0
  obtain ⟨b, hb⟩ := hasDerivAt_unit (f := fun σ => deriv (γ σ) u) h2.hasDerivAt h0
  rw [ha.deriv, hb.deriv, SolidAngle.apply_smul _ _ _ (inv_pos.2 (norm_pos_iff.2 h0)),
    SolidAngle.apply_add_radial]
  rfl

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun w => (!₂[f w, g w, h w] : Space)) !₂[f', g', h'] x := by
  have H : HasDerivAt (fun w => ![f w, g w, h w]) ![f', g', h'] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt x H

/-- A family of parabolas, whose tangent vectors are `(1, u, τ)`. -/
def parabola (τ u : ℝ) : Space := !₂[u, u ^ 2 / 2, τ * u]

theorem deriv_parabola (τ u : ℝ) : deriv (parabola τ) u = !₂[1, u, τ] := by
  refine (hasDerivAt_vec (hasDerivAt_id u) ?_ ?_).deriv
  · simpa using (hasDerivAt_pow 2 u).div_const 2
  · simpa using (hasDerivAt_id u).const_mul τ

/-- Value: the tangent vectors `(1, u, τ)` pass `(1, 0, 0)` with the velocities of the second and of
the third basis vector, which span one unit of area, out of `4π`. -/
theorem tangentAreaForm_parabola : tangentAreaForm parabola 0 0 = (4 * π)⁻¹ := by
  have h1 : deriv (deriv (parabola 0)) 0 = !₂[0, 1, 0] := by
    rw [funext (deriv_parabola 0)]
    exact (hasDerivAt_vec (hasDerivAt_const _ _) (hasDerivAt_id _) (hasDerivAt_const _ _)).deriv
  have h2 : deriv (fun σ => deriv (parabola σ) 0) 0 = !₂[0, 0, 1] := by
    rw [funext fun σ => deriv_parabola σ 0]
    exact (hasDerivAt_vec (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id _)).deriv
  rw [tangentAreaForm, h1, h2, deriv_parabola, SolidAngle.apply_eq_det, Matrix.det_fin_three]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- A family of helices: the tangent direction at `u` has the spherical coordinates `(τ, u)`. -/
def helix (τ u : ℝ) : Space := !₂[sin τ * sin u, -(sin τ * cos u), cos τ * u]

theorem deriv_helix (τ u : ℝ) : deriv (helix τ) u = !₂[sin τ * cos u, sin τ * sin u, cos τ] := by
  refine (hasDerivAt_vec ((hasDerivAt_sin u).const_mul (sin τ)) ?_ ?_).deriv
  · simpa using ((hasDerivAt_cos u).const_mul (sin τ)).fun_neg
  · simpa using (hasDerivAt_id u).const_mul (cos τ)

/-- Value: the helices, whose tangent directions run through the sphere once for `0 < τ < π` and
`0 < u < 2π`, with the density `sin τ / 4π` of the colatitude and the longitude, have the value
`-sin τ / 4π`: the longitude comes first. -/
theorem tangentAreaForm_helix (τ u : ℝ) : tangentAreaForm helix τ u = -(sin τ / (4 * π)) := by
  have h1 : deriv (deriv (helix τ)) u = !₂[-(sin τ * sin u), sin τ * cos u, 0] := by
    rw [funext (deriv_helix τ)]
    refine (hasDerivAt_vec ?_ ((hasDerivAt_sin u).const_mul (sin τ)) (hasDerivAt_const u _)).deriv
    simpa using (hasDerivAt_cos u).const_mul (sin τ)
  have h2 : deriv (fun σ => deriv (helix σ) u) τ = !₂[cos τ * cos u, cos τ * sin u, -sin τ] := by
    rw [funext fun σ => deriv_helix σ u]
    exact (hasDerivAt_vec ((hasDerivAt_sin τ).mul_const _) ((hasDerivAt_sin τ).mul_const _)
      (hasDerivAt_cos τ)).deriv
  have h3 : ‖(!₂[sin τ * cos u, sin τ * sin u, cos τ] : Space)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (sin τ * cos u) ^ 2 + (sin τ * sin u) ^ 2 + cos τ ^ 2 = 1
    linear_combination sin τ ^ 2 * sin_sq_add_cos_sq u + sin_sq_add_cos_sq τ
  rw [tangentAreaForm, h1, h2, deriv_helix, SolidAngle.apply_eq_det, h3, Matrix.det_fin_three]
  simp
  field_simp
  linear_combination -sin τ * (sin τ ^ 2 + cos τ ^ 2) * sin_sq_add_cos_sq u -
    sin τ * sin_sq_add_cos_sq τ

variable {δ : ℝ → Space}

/-- Degenerate case: translations of a curve keep its tangent directions. -/
theorem tangentAreaForm_translation (a : Space) (τ u : ℝ) :
    tangentAreaForm (fun σ w => δ w + σ • a) τ u = 0 := by
  have h : (fun σ : ℝ => deriv (fun w => δ w + σ • a) u) = fun _ => deriv δ u :=
    funext fun σ => deriv_add_const _
  have h2 : deriv (fun σ : ℝ => deriv (fun w => δ w + σ • a) u) τ = 0 := by
    rw [h, deriv_const]
  rw [tangentAreaForm, h2]
  exact ContinuousAlternatingMap.map_coord_zero _ (1 : Fin 2) rfl

/-- Degenerate case: a curve that slides along itself sweeps out no area. -/
theorem tangentAreaForm_slide (τ u : ℝ) : tangentAreaForm (fun σ w => δ (w + σ)) τ u = 0 := by
  have h1 : ∀ σ, deriv (fun w => δ (w + σ)) = fun w => deriv δ (w + σ) := fun σ =>
    funext fun w => deriv_comp_add_const _ _ _
  have h2 : deriv (fun σ => deriv (fun w => δ (w + σ)) u) τ = deriv (deriv δ) (u + τ) := by
    rw [funext fun σ => congrFun (h1 σ) u]
    exact deriv_comp_const_add _ _ _
  rw [tangentAreaForm, h2, h1, deriv_comp_add_const]
  exact ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)

/-- Property: a positive dilation of space does not change the value. -/
theorem tangentAreaForm_dilation {r : ℝ} (hr : 0 < r) (γ : ℝ → ℝ → Space) (τ u : ℝ) :
    tangentAreaForm (fun σ w => r • γ σ w) τ u = tangentAreaForm γ τ u := by
  have h1 : ∀ σ, deriv (fun w => r • γ σ w) = fun w => r • deriv (γ σ) w := fun σ =>
    funext fun w => deriv_fun_const_smul_field _ _
  rw [tangentAreaForm, funext fun σ => congrFun (h1 σ) u, h1, deriv_fun_const_smul_field,
    deriv_fun_const_smul_field, SolidAngle.apply_smul _ _ _ hr]
  rfl

end Published3.TangentAreaFormSanity

end
