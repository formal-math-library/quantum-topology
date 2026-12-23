import Canon.Probability.RandomMatrix.ExternalField
import Canon.Probability.RandomMatrix.ExternalField.Sanity

noncomputable section

open Polynomial

namespace QT.Witnesses.Probability.RandomMatrix.ExternalField

/-- The source `Λ̂ = diag(1, 2)`. -/
def kontsevichSource : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]

/-- `diag(1, 2)` is Hermitian. -/
theorem kontsevichSource_isHermitian : kontsevichSource.IsHermitian := by
  rw [kontsevichSource, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

/-- The Kontsevich-type `2 × 2` model with cubic potential `V(t) = t³/3` and source
`Λ̂ = diag(1, 2)` (Eynard–Orantin, §10.4, the matrix model with external field; the
Kontsevich integral is its cubic case). -/
def kontsevichModel : _root_.RandomMatrix.ExternalFieldModel 2 where
  source := kontsevichSource
  source_isHermitian := kontsevichSource_isHermitian
  numer := X ^ 2
  denom := 1
  denom_ne_zero := one_ne_zero
  numer_denom_coprime := isCoprime_one_right
  potential t := ((t ^ 3 / 3 : ℝ) : ℂ)
  hasDerivAt_potential t _ := by
    have h : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
    simpa using h.ofReal_comp

/-- The source of `kontsevichModel` is not a scalar matrix: its diagonal entries differ. -/
theorem kontsevichModel_source_ne_scalar (c : ℂ) :
    kontsevichModel.source ≠ Matrix.scalar (Fin 2) c := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  simp [kontsevichModel, kontsevichSource] at h0 h1
  rw [← h0] at h1
  norm_num at h1

end QT.Witnesses.Probability.RandomMatrix.ExternalField

