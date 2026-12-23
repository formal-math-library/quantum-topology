import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Products and inverses of matrices vary smoothly

The entries of a product of matrices are smooth with those of the factors, and those of the
inverse where it exists.

## Main results

* `TangleGeneral.Higher.contDiffAt_mul_apply`, `contDiffAt_det`, `contDiffAt_inv_apply`
-/

open Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {r : WithTop ℕ∞} {x : P}
  {l m o : ℕ}

/-- The entries of a product are smooth with those of the factors. -/
theorem contDiffAt_mul_apply {M : P → Matrix (Fin l) (Fin m) ℝ} {N : P → Matrix (Fin m) (Fin o) ℝ}
    (hM : ∀ a b, ContDiffAt ℝ r (fun y ↦ M y a b) x)
    (hN : ∀ a b, ContDiffAt ℝ r (fun y ↦ N y a b) x) (a : Fin l) (b : Fin o) :
    ContDiffAt ℝ r (fun y ↦ (M y * N y) a b) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun c _ ↦ (hM a c).mul (hN c b)

/-- The determinant is smooth with the entries. -/
theorem contDiffAt_det {M : P → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ a b, ContDiffAt ℝ r (fun y ↦ M y a b) x) :
    ContDiffAt ℝ r (fun y ↦ (M y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM _ _)

/-- The entries of the inverse are smooth where it exists. -/
theorem contDiffAt_inv_apply {M : P → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ a b, ContDiffAt ℝ r (fun y ↦ M y a b) x) (h : IsUnit (M x).det) (a b : Fin m) :
    ContDiffAt ℝ r (fun y ↦ (M y)⁻¹ a b) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((contDiffAt_det hM).inv h.ne_zero).mul (contDiffAt_det fun i k ↦ ?_)
  rcases eq_or_ne i b with rfl | hi
  · simp only [updateRow_self]
    exact contDiffAt_const
  · simp only [updateRow_ne hi]
    exact hM i k

end TangleGeneral.Higher
