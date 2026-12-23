/-
Tests for the quantity of Hamilton's gradient estimate.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Published3.Riemannian.GradientEstimate

/-!
# Tests for `Published3.Riemannian.hamiltonGradientQuantity`

* It is at most `0` exactly when `a |∇f|² / f² ≤ log (A / f)`, the gradient estimate.
* It vanishes for the constant function `A`.
* For the solution `e^(x + t)` of the heat equation on the line, with `a = t` and `A = 1`, it is a
  solution of the heat equation.
-/

namespace Published3.Riemannian.GradientEstimateSanity

/-- Property of the source. At a point where `f` is positive the quantity is at most `0` exactly
when the gradient estimate `a |∇f|² / f² ≤ log (A / f)` holds there. -/
theorem nonpos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (a A : ℝ) {f : E → ℝ} {y : E} (hf : 0 < f y) :
    hamiltonGradientQuantity g a A f y ≤ 0 ↔
      a * (g y (gradient g f y) (gradient g f y) / f y ^ 2) ≤ Real.log (A / f y) := by
  rw [hamiltonGradientQuantity, sub_nonpos, ← mul_le_mul_iff_right₀ hf]
  field_simp

/-- Value. The quantity vanishes for the constant function `A`. -/
theorem const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) {A : ℝ} (hA : A ≠ 0) (y : E) :
    hamiltonGradientQuantity g a A (fun _ => A) y = 0 := by
  simp [hamiltonGradientQuantity, gradient_eq_inverse, hA]

/-- Value. On the line the quantity of `e^(x + t)` with the bound `1` is
`(a + t + x) e^(x + t)`. -/
theorem exp_line (a t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    hamiltonGradientQuantity (fun _ => innerSL ℝ) a 1 (fun x => Real.exp (x 0 + t)) y =
      (a + t + y 0) * Real.exp (y 0 + t) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (x 0 + t)) y =
      innerSL ℝ (EuclideanSpace.single 0 (Real.exp (y 0 + t))) := by
    have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => p x + t) p y :=
      p.hasFDerivAt.add_const t
    refine h.exp.fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp [p]
  have he := Real.exp_ne_zero (y 0 + t)
  rw [hamiltonGradientQuantity, FlatMetric.gradient_eq h1, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, one_div, Real.log_inv, Real.log_exp]
  simp
  field_simp
  ring

/-- Example. For the positive solution `e^(x + t)` of the heat equation on the line the quantity
with `a = t` and the bound `1` solves the heat equation itself. -/
theorem heat_line (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt
      (fun s => hamiltonGradientQuantity (fun _ => innerSL ℝ) s 1 (fun x => Real.exp (x 0 + s)) y)
      (laplacian (fun _ => innerSL ℝ)
        (hamiltonGradientQuantity (fun _ => innerSL ℝ) t 1 fun x => Real.exp (x 0 + t)) y) t := by
  have h1 : hamiltonGradientQuantity (fun _ => innerSL ℝ) t 1
      (fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (x 0 + t)) =
        fun x => (fun r => (t + t + r) * Real.exp (r + t)) (x 0) := funext fun x => exp_line t t x
  have h2 : ∀ c : ℝ, deriv (fun r => (c + r) * Real.exp (r + t)) =
      fun r => (c + 1 + r) * Real.exp (r + t) := fun c => funext fun r => by
    have h := ((hasDerivAt_id' r).const_add c).mul ((hasDerivAt_id' r).add_const t).exp
    refine h.deriv.trans ?_
    ring
  simp only [exp_line]
  rw [h1, FlatMetric.laplacian_coord (φ := fun r => (t + t + r) * Real.exp (r + t)) (by fun_prop),
    h2, h2]
  have h := (((hasDerivAt_id' t).add (hasDerivAt_id' t)).add_const (y 0)).mul
    ((hasDerivAt_id' t).const_add (y 0)).exp
  refine h.congr_deriv ?_
  simp
  ring

end Published3.Riemannian.GradientEstimateSanity
