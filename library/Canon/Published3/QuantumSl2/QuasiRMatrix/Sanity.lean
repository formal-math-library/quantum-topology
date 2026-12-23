/-
Tests for the quasi-R-matrix of quantum `sl₂` and the Cartan factor.
-/
import Canon.Published3.QuantumSl2.QuasiRMatrix
import Canon.Published3.QuantumSl2.RMatrixCoefficient
import Canon.Lemmas.QuantumSl2.RMatrix

/-!
# Tests for the two factors of the R-matrix

* Their product is the R-matrix.
* The quasi-R-matrix is the sum of the terms `E ^ n ⊗ F ^ n` with the coefficients of the universal
  R-matrix, and it is invertible.  It intertwines the coproduct with the coproduct at `q⁻¹`.
* On the square of the two-dimensional module the quasi-R-matrix is `1 + (q - q⁻¹) E ⊗ F`, and the
  Cartan factor is diagonal with the entries `s`, `s⁻¹`, `s⁻¹`, `s`.
-/

namespace Published3.QuantumSl2.QuasiRMatrixSanity

open _root_.QuantumSl2 _root_.QuantumSl2.WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

/-- **The R-matrix is the product of its two factors.** -/
theorem cartanFactor_mul_quasiRMatrix {s : kˣ} (X Y : WeightModuleB (s ^ 2)) :
    cartanFactor X Y * quasiRMatrix X Y = rMatrix X Y :=
  rfl

/-- The terms of the quasi-R-matrix. -/
theorem quasiRMatrix_eq_sum {q : kˣ} (X Y : WeightModuleB q) :
    quasiRMatrix X Y = ∑ n ∈ Finset.range (Fintype.card X.ι),
      rMatrixCoeff q n • ((X.E ^ n) ⊗ₖ (Y.F ^ n)) := by
  rw [quasiRMatrix, theta_def, qExp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, kronecker_pow, smul_smul, qExpCoeff, rMatrixCoeff, lam, Units.val_inv_eq_inv_val,
    div_mul_eq_mul_div]

/-- **Example.**  The quasi-R-matrix on the square of the two-dimensional module. -/
theorem quasiRMatrix_stdModule (q : kˣ) : quasiRMatrix (stdModule q) (stdModule q) =
    1 + ((q : k) - (q : k)⁻¹) • ((stdModule q).E ⊗ₖ (stdModule q).F) := by
  rw [quasiRMatrix_eq_sum, show Fintype.card (stdModule q).ι = 2 from Fintype.card_fin 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [rMatrixCoeff, QuantumGroup.qFactorial]

/-- The quasi-R-matrix is invertible. -/
theorem isUnit_quasiRMatrix {s : kˣ} (X Y : WeightModuleB (s ^ 2)) : IsUnit (quasiRMatrix X Y) :=
  isUnit_theta X Y

/-- The quasi-R-matrix intertwines the coproduct `E ⊗ K + 1 ⊗ E` with `E ⊗ K⁻¹ + 1 ⊗ E`. -/
theorem quasiRMatrix_mul_E {s : kˣ} (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X) :
    quasiRMatrix X Y * (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (X.E ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) * quasiRMatrix X Y :=
  theta_mul_E X Y hX

/-- The quasi-R-matrix intertwines the coproduct `F ⊗ 1 + K⁻¹ ⊗ F` with `F ⊗ 1 + K ⊗ F`. -/
theorem quasiRMatrix_mul_F {s : kˣ} (X Y : WeightModuleB (s ^ 2)) (hY : IsRestricted Y) :
    quasiRMatrix X Y * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) =
      (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.F) * quasiRMatrix X Y :=
  theta_mul_F X Y hY

/-- The entries of the Cartan factor. -/
theorem cartanFactor_apply {s : kˣ} (X Y : WeightModuleB (s ^ 2)) (p p' : X.ι × Y.ι) :
    cartanFactor X Y p p' = if p = p' then ((s ^ (X.wt p.1 * Y.wt p.2) : kˣ) : k) else 0 :=
  cartan_apply X Y p p'

/-- **Example.**  The Cartan factor on the square of the two-dimensional module. -/
theorem cartanFactor_stdModule (s : kˣ) (i j : Fin 2) :
    cartanFactor (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (i, j) =
      if i = j then (s : k) else (s : k)⁻¹ := by
  rw [cartanFactor_apply, if_pos rfl]
  fin_cases i <;> fin_cases j <;> simp [stdModule]

end Published3.QuantumSl2.QuasiRMatrixSanity
