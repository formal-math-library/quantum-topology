/-
Tests for the quasi-R-matrix of the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.UnrolledSl2.QuasiRMatrix
import Canon.Published3.UnrolledSl2.CartanOperator
import Canon.Lemmas.Links3.UnrolledSl2.QuasiRMatrix
import Canon.Lemmas.QuantumSl2Unrolled.FundamentalRep

/-!
# Tests for the quasi-R-matrix of the restricted unrolled quantum group of `sl(2)`

* The R-matrix of the library on two weight modules is `q ^ (H ⊗ H / 2)` after the action of the
  quasi-R-matrix.
* The quasi-R-matrix turns the coproduct into the one with `K` and `K⁻¹` exchanged.
* The quasi-R-matrix is invertible, and the counit takes its first factor to `1`.
* Values at `r = 1`, `2` and `3`; the value at `r = 2` is not `1`.
-/

namespace Published3

namespace UnrolledSl2

open QuantumSl2 QuantumSl2.Restricted
open scoped TensorProduct

variable {r : ℕ}

/-- The R-matrix of two weight modules is the operator `q ^ (H ⊗ H / 2)` after the action of the
quasi-R-matrix on their tensor product. -/
theorem R_eq_cartanOperator_comp_quasiRMatrix (M N : WeightModule r) :
    WeightModule.R M N = cartanOperator M N ∘ₗ
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map M.ρ N.ρ (quasiRMatrix r)) := by
  simp only [WeightModule.R, quasiRMatrix, map_sum, map_smul, Algebra.TensorProduct.map_tmul,
    map_pow, Module.endTensorEndAlgHom_apply]
  rfl

/-- The square of the parameter `q = exp (π i / r)` is the power `q ^ 2`. -/
theorem qRootUnit_sq (r : ℕ) : ((qRootUnit r : ℂˣ) : ℂ) ^ 2 = qPow r 2 := by
  change qPow r 1 ^ 2 = _
  rw [qPow, qPow, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The inverse square of the parameter `q = exp (π i / r)` is the power `q ^ (-2)`. -/
theorem qRootUnit_inv_sq (r : ℕ) : (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) ^ 2 = qPow r (-2) := by
  rw [Units.val_inv_eq_inv_val, inv_pow, qRootUnit_sq, qPow, qPow, ← Complex.exp_neg]
  congr 1
  ring

/-- The relation `E F - F E = {1}⁻¹ (K - K⁻¹)`. -/
theorem gen_E_mul_gen_F_sub : (gen .E * gen .F - gen .F * gen .E : Restricted ℂ (qRootUnit r) r) =
    (qBracket r 1)⁻¹ • (gen .K - gen .Kinv) := by
  rw [EF_sub, Units.val_inv_eq_inv_val]
  congr 2
  change qPow r 1 - (qPow r 1)⁻¹ = qPow r 1 - qPow r (-1)
  rw [qPow, qPow, ← Complex.exp_neg]
  congr 2
  ring

/-- The quasi-R-matrix `Θ` turns the coproduct of `E` into the one with `K⁻¹` in place of `K`:
`Θ (1 ⊗ E + E ⊗ K) = (1 ⊗ E + E ⊗ K⁻¹) Θ`. -/
theorem quasiRMatrix_mul_comul_E :
    quasiRMatrix r * (1 ⊗ₜ[ℂ] gen .E + gen .E ⊗ₜ[ℂ] gen .K) =
      (1 ⊗ₜ[ℂ] gen .E + gen .E ⊗ₜ[ℂ] gen .Kinv) * quasiRMatrix r :=
  sum_rCoeff_smul_mul_eq (sub_eq_iff_eq_add'.1 gen_E_mul_gen_F_sub)
    (KF.trans (congrArg (· • _) (qRootUnit_inv_sq r)))
    (KinvF.trans (congrArg (· • _) (qRootUnit_sq r))) E_pow

/-- The quasi-R-matrix `Θ` turns the coproduct of `F` into the one with `K` in place of `K⁻¹`:
`Θ (K⁻¹ ⊗ F + F ⊗ 1) = (K ⊗ F + F ⊗ 1) Θ`. -/
theorem quasiRMatrix_mul_comul_F :
    quasiRMatrix r * (gen .Kinv ⊗ₜ[ℂ] gen .F + gen .F ⊗ₜ[ℂ] 1) =
      (gen .K ⊗ₜ[ℂ] gen .F + gen .F ⊗ₜ[ℂ] 1) * quasiRMatrix r := by
  have h : (gen .F * gen .E - gen .E * gen .F : Restricted ℂ (qRootUnit r) r) =
      (qBracket r 1)⁻¹ • (gen .Kinv - gen .K) :=
    (neg_sub _ _).symm.trans ((congrArg Neg.neg gen_E_mul_gen_F_sub).trans
      ((smul_neg _ _).symm.trans (congrArg _ (neg_sub _ _))))
  have key := congrArg (Algebra.TensorProduct.comm ℂ _ _)
    (sum_rCoeff_smul_mul_eq (x := (gen .F : Restricted ℂ (qRootUnit r) r))
      (sub_eq_iff_eq_add'.1 h) (KinvE.trans (congrArg (· • _) (qRootUnit_inv_sq r)))
      (KE.trans (congrArg (· • _) (qRootUnit_sq r))) F_pow)
  simp only [map_mul, map_add, map_sum, map_smul, Algebra.TensorProduct.comm_tmul] at key
  exact (congrArg (quasiRMatrix r * ·) (add_comm _ _)).trans
    (key.trans (congrArg (· * quasiRMatrix r) (add_comm _ _)))

/-- The quasi-R-matrix is invertible, as a polynomial in the nilpotent element `E ⊗ F` with constant
term `1`. -/
theorem isUnit_quasiRMatrix [NeZero r] : IsUnit (quasiRMatrix r) := by
  have hE : (gen .E : Restricted ℂ (qRootUnit r) r) ^ r = 0 := E_pow
  have h := isUnit_sum_smul_pow (r := r) (m := r)
    (x := (gen .E ⊗ₜ[ℂ] gen .F : Restricted ℂ (qRootUnit r) r ⊗[ℂ] Restricted ℂ (qRootUnit r) r))
    (by rw [Algebra.TensorProduct.tmul_pow, hE, TensorProduct.zero_tmul])
    (c := QuantumGroup.UnrolledSl2.WeightModuleB.rCoeff r)
    (by simp [QuantumGroup.UnrolledSl2.WeightModuleB.rCoeff, CGP.qPow, CGP.qBraceFactorial])
    (NeZero.ne r)
  simp only [Algebra.TensorProduct.tmul_pow] at h
  exact h

/-- The counit takes the first factor of the quasi-R-matrix to `1`. -/
theorem counit_quasiRMatrix [NeZero r] (S : HopfStructure ℂ (qRootUnit r) r) :
    Algebra.TensorProduct.map S.counit (.id ℂ _) (quasiRMatrix r) = 1 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  rw [quasiRMatrix, Finset.sum_range_succ']
  simp [S.counit_E, qPow, Algebra.TensorProduct.one_def]

/-- For `r = 1` the quasi-R-matrix is `1`. -/
theorem quasiRMatrix_one : quasiRMatrix 1 = 1 := by
  simp [quasiRMatrix, qPow, Algebra.TensorProduct.one_def]

/-- For `r = 2`, where `q = i`, the quasi-R-matrix is `1 ⊗ 1 + 2 i E ⊗ F`. -/
theorem quasiRMatrix_two :
    quasiRMatrix 2 = 1 ⊗ₜ[ℂ] 1 + (2 * Complex.I) • (gen .E ⊗ₜ[ℂ] gen .F) := by
  have h1 : qBracket 2 1 = 2 * Complex.I := by
    have e1 : (Real.pi : ℂ) * Complex.I * 1 / (2 : ℕ) = Real.pi / 2 * Complex.I := by
      push_cast; ring
    have e2 : (Real.pi : ℂ) * Complex.I * (-1) / (2 : ℕ) = -(Real.pi / 2 * Complex.I) := by
      push_cast; ring
    rw [qBracket, qPow, qPow, e1, e2, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
    ring
  have h2 : qBracket 2 1 ^ 2 / qBracket 2 1 = 2 * Complex.I := by
    rw [pow_two, mul_self_div_self, h1]
  simp [quasiRMatrix, Finset.sum_range_succ, qPow, h2]

/-- For `r = 3`, where `q = exp (π i / 3)` and `{2} = {1}`, the coefficient of `E² ⊗ F²` is
`{1}² q`. -/
theorem quasiRMatrix_three :
    quasiRMatrix 3 = 1 ⊗ₜ[ℂ] 1 + qBracket 3 1 • (gen .E ⊗ₜ[ℂ] gen .F) +
      (qBracket 3 1 ^ 2 * qPow 3 1) • ((gen .E ^ 2) ⊗ₜ[ℂ] (gen .F ^ 2)) := by
  have h1 : qBracket 3 1 ≠ 0 := qBracket_one_ne_zero 3
  have hpow (x : ℂ) : qPow 3 (x + 3) = -qPow 3 x := by
    have e : (Real.pi : ℂ) * Complex.I * (x + 3) / (3 : ℕ) =
        Real.pi * Complex.I * x / (3 : ℕ) + Real.pi * Complex.I := by push_cast; ring
    rw [qPow, qPow, e, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : qBracket 3 2 = qBracket 3 1 := by
    have e1 := hpow (-1)
    have e2 := hpow (-2)
    norm_num at e1 e2
    rw [qBracket, qBracket, e1, e2]
    ring
  have c1 : qBracket 3 1 ^ 2 / qBracket 3 1 = qBracket 3 1 := by rw [pow_two, mul_self_div_self]
  have c2 : qBracket 3 1 ^ 4 / (qBracket 3 1 * qBracket 3 2) = qBracket 3 1 ^ 2 := by
    rw [h2]
    field_simp
  have q0 : qPow 3 0 = 1 := by simp [qPow]
  have hI : Finset.Icc 1 2 = {1, 2} := rfl
  norm_num [quasiRMatrix, Finset.sum_range_succ, q0, c1, c2, hI]

/-- The quasi-R-matrix is not `1`: for `r = 2` the matrix units by which `E` and `F` act on `ℂ ^ 2`
detect the term `E ⊗ F`. -/
theorem quasiRMatrix_two_ne_one : quasiRMatrix 2 ≠ 1 := by
  intro h
  have hq : ((qRootUnit 2 : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
    have e : (Real.pi : ℂ) * Complex.I * 2 / (2 : ℕ) = Real.pi * Complex.I := by push_cast; ring
    rw [qRootUnit_sq, qPow, e, Complex.exp_pi_mul_I]
    norm_num
  have h' := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2) ∘ₗ (fundamentalRep le_rfl hq).toLinearMap)
    (Matrix.entryLinearMap ℂ ℂ (1 : Fin 2) (0 : Fin 2) ∘ₗ (fundamentalRep le_rfl hq).toLinearMap))
    (quasiRMatrix_two.symm.trans h)
  simp [Algebra.TensorProduct.one_def, fundamentalRep_gen, fundamentalMatrix] at h'

end UnrolledSl2

end Published3
