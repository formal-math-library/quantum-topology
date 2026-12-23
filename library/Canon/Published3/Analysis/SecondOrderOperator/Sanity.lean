/-
Tests for linear differential operators of second order.
-/
import Canon.Published3.Analysis.SecondOrderOperator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Tests for second-order differential operators

* On `ℝⁿ`, along the coordinate fields, the operator is `∑ aᵢⱼ ∂ᵢ ∂ⱼ u + ∑ bᵢ ∂ᵢ u + c u`; with the
  identity matrix alone it is the Laplacian.
* The vector fields are applied one after the other: for the field `x d/dx` of the line, the square
  of the field sends `x³` to `9 x³`.
* The operator is linear on functions of class `C²`.
-/

namespace Published3

open scoped Laplacian ContDiff

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Fintype ι]

/-- A constant vector field is applied to a derivative by the second derivative. -/
theorem secondOrderOperator_const {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) (v : ι → E)
    (a : E → Matrix ι ι ℝ) (b : E → ι → ℝ) (c : E → ℝ) :
    secondOrderOperator (fun i _ => v i) a b c u x =
      ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x (v i) (v j) +
        ∑ i, b x i • fderiv ℝ u x (v i) + c x • u x := by
  have h : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ u y (v j)) x (v i) =
      fderiv ℝ (fderiv ℝ u) x (v i) (v j) := by
    intro i j
    rw [fderiv_clm_apply h (differentiableAt_const _)]
    simp
  simp only [secondOrderOperator, h2]

/-- With the identity matrix along the coordinate fields the operator is the Laplacian. -/
theorem secondOrderOperator_eq_laplacian [DecidableEq ι] {u : EuclideanSpace ℝ ι → F}
    {x : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u x) :
    secondOrderOperator (fun i _ => EuclideanSpace.single i 1) (fun _ => 1) 0 0 u x = Δ u x := by
  rw [secondOrderOperator_const hu,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun ι ℝ)]
  simp [Matrix.one_apply, iteratedFDeriv_two_apply]

/-- On the line the square of the vector field `x d/dx` sends `x³` to `9 x³`. -/
theorem secondOrderOperator_euler :
    secondOrderOperator (fun (_ : Unit) x => x) (fun _ => 1) 0 0 (fun x : ℝ => x ^ 3) 2 = 72 := by
  have h : ∀ y : ℝ, fderiv ℝ (fun x : ℝ => x ^ 3) y y = 3 * y ^ 3 := by
    intro y
    rw [(hasDerivAt_pow 3 y).hasFDerivAt.fderiv]
    simp
    ring
  simp [secondOrderOperator, h, ((hasDerivAt_pow 3 (2 : ℝ)).const_mul 3).deriv]
  norm_num

/-- In the plane the operator `2 x ∂ₓ ∂ᵧ + ∂ᵧ + 5` sends `x² y` to `5 x² + 5 x² y`. -/
theorem secondOrderOperator_plane :
    secondOrderOperator (fun (i : Fin 2) _ => EuclideanSpace.single i (1 : ℝ))
      (fun x => !![0, 2 * x 0; 0, 0]) (fun _ => ![0, 1]) (fun _ => 5)
      (fun x : EuclideanSpace ℝ (Fin 2) => x 0 ^ 2 * x 1) !₂[2, 2] = 60 := by
  have h0 : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    fun i _ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : ∀ y, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x 0 ^ 2 * x 1) y
      (EuclideanSpace.single 1 1) = y 0 ^ 2 := by
    intro y
    rw [(((h0 0 y).pow 2).fun_mul (h0 1 y)).fderiv]
    simp
  have h2 : ∀ y, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x 0 ^ 2) y
      (EuclideanSpace.single 0 1) = 2 * y 0 := by
    intro y
    rw [((h0 0 y).pow 2).fderiv]
    simp
  simp [secondOrderOperator, Fin.sum_univ_two, h1, h2]
  norm_num

/-- The operator is additive on functions of class `C²`. -/
theorem secondOrderOperator_add {X : ι → E → E} (hX : ∀ i, Differentiable ℝ (X i))
    (a : E → Matrix ι ι ℝ) (b : E → ι → ℝ) (c : E → ℝ) {u v : E → F} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) :
    secondOrderOperator X a b c (u + v) =
      secondOrderOperator X a b c u + secondOrderOperator X a b c v := by
  ext x
  have h : ∀ {w : E → F}, ContDiff ℝ 2 w → ∀ j,
      DifferentiableAt ℝ (fun y => fderiv ℝ w y (X j y)) x :=
    fun hw j => ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).clm_apply
      (hX j) x
  have h1 : ∀ y, fderiv ℝ (u + v) y = fderiv ℝ u y + fderiv ℝ v y := fun y =>
    fderiv_add (hu.differentiable two_ne_zero y) (hv.differentiable two_ne_zero y)
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ u y (X j y) + fderiv ℝ v y (X j y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (X j y)) x + fderiv ℝ (fun y => fderiv ℝ v y (X j y)) x :=
    fun j => fderiv_add (h hu j) (h hv j)
  simp only [secondOrderOperator, Pi.add_apply, h1, add_apply, h2,
    smul_add, Finset.sum_add_distrib]
  abel

end Published3
