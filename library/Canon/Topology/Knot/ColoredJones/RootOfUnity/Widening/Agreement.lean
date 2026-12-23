import Canon.Topology.Knot.ColoredJones.RootOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex


namespace ColoredJones.halfRoot

theorem expPrimitiveRoot_eq_halfRoot_sq (N : ℕ) :
    Complex.expPrimitiveRoot N = (halfRoot N : ℂ) ^ 2 := by
  rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
    ← Complex.exp_nat_mul, Complex.expPrimitiveRoot]
  congr 1
  push_cast
  ring

theorem val_zero_and_val_one :
    (halfRoot 0 : ℂ) = 1 ∧ (halfRoot 1 : ℂ) = -1 := by
  refine ⟨?_, ?_⟩
  · rw [show (halfRoot 0 : ℂ) = Complex.exp (1 * Real.pi * Complex.I / (0 : ℕ)) from rfl]
    simp
  · rw [show (halfRoot 1 : ℂ) = Complex.exp (1 * Real.pi * Complex.I / (1 : ℕ)) from rfl]
    simp [Complex.exp_pi_mul_I]

end ColoredJones.halfRoot

namespace QuantumSl2.UqAtRoot

open ColoredJones

theorem halfRoot_sub_inv_ne_zero (N : ℕ) (hN : 2 ≤ N) :
    (halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹ ≠ 0 := by
  intro h
  have hs : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : ((halfRoot N : ℂ) ^ 2) = 1 := by
    have := congrArg (· * (halfRoot N : ℂ)) h
    simp only [sub_mul, inv_mul_cancel₀ hs, zero_mul, sub_eq_zero] at this
    rw [sq, this]
  have hq : IsPrimitiveRoot ((halfRoot N : ℂ) ^ 2) N := by
    convert Complex.isPrimitiveRoot_exp N (by omega) using 1
    rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h2] at hq
  have := hq.eq_orderOf
  rw [orderOf_one] at this
  omega

theorem E_mul_F_sub_F_mul_E (N : ℕ) (hN : 2 ≤ N) :
    (UqTilde.gen (halfRoot N) .E * UqTilde.gen (halfRoot N) .F -
        UqTilde.gen (halfRoot N) .F * UqTilde.gen (halfRoot N) .E : UqAtRoot N) =
      ((halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹)⁻¹ •
        (UqTilde.gen (halfRoot N) .kHalf ^ 2 - UqTilde.gen (halfRoot N) .kHalfInv ^ 2) := by
  have h := RingQuot.mkAlgHom_rel ℂ (HalfRel.E_F (q := halfRoot N))
  simp only [map_mul, map_smul, map_sub, map_pow] at h
  change ((halfRoot N : ℂ) - ((halfRoot N)⁻¹ : ℂˣ)) • (UqTilde.gen _ .E * UqTilde.gen _ .F -
    UqTilde.gen _ .F * UqTilde.gen _ .E) =
      UqTilde.gen _ .kHalf ^ 2 - UqTilde.gen _ .kHalfInv ^ 2 at h
  rw [Units.val_inv_eq_inv_val] at h
  rw [← h, smul_smul, inv_mul_cancel₀ (halfRoot_sub_inv_ne_zero N hN), one_smul]

theorem kHalf_mul_E (N : ℕ) :
    (UqTilde.gen (halfRoot N) .kHalf * UqTilde.gen (halfRoot N) .E : UqAtRoot N) =
      (halfRoot N : ℂ) • (UqTilde.gen (halfRoot N) .E * UqTilde.gen (halfRoot N) .kHalf) := by
  have h := RingQuot.mkAlgHom_rel ℂ (HalfRel.E_kHalf (q := halfRoot N))
  simp only [map_mul, map_smul] at h
  change UqTilde.gen _ .E * UqTilde.gen _ .kHalf =
    _ • (UqTilde.gen _ .kHalf * UqTilde.gen _ .E) at h
  rw [h, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

theorem kHalf_mul_F (N : ℕ) :
    (UqTilde.gen (halfRoot N) .kHalf * UqTilde.gen (halfRoot N) .F : UqAtRoot N) =
      (halfRoot N : ℂ)⁻¹ • (UqTilde.gen (halfRoot N) .F * UqTilde.gen (halfRoot N) .kHalf) := by
  have h := RingQuot.mkAlgHom_rel ℂ (HalfRel.F_kHalf (q := halfRoot N))
  simp only [map_mul, map_smul] at h
  change UqTilde.gen _ .F * UqTilde.gen _ .kHalf =
    _ • (UqTilde.gen _ .kHalf * UqTilde.gen _ .F) at h
  rw [h, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]

end QuantumSl2.UqAtRoot

namespace ColoredJones.transformRMatrix

open Matrix

open scoped Kronecker

theorem matrixW_transpose (N : ℕ) : (matrixW N)ᵀ = matrixW N := by
  ext i j
  simp only [matrixW, Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_mul]
  ring_nf

theorem eq_transpose_printed (N : ℕ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    transformRMatrix N R = ((matrixW N ⊗ₖ matrixW N) * (1 ⊗ₖ matrixD N) * Rᵀ *
      (1 ⊗ₖ (matrixD N)⁻¹) * ((matrixW N)⁻¹ ⊗ₖ (matrixW N)⁻¹))ᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_nonsing_inv, matrixW_transpose, Matrix.transpose_one, matrixD,
    Matrix.diagonal_transpose, transformRMatrix, Matrix.mul_assoc]

end ColoredJones.transformRMatrix

namespace ColoredJones.transformedJonesRMatrix

open Matrix

open scoped Kronecker

theorem transpose_eq_printed (N : ℕ) :
    (transformedJonesRMatrix N)ᵀ = (matrixW N ⊗ₖ matrixW N) * (1 ⊗ₖ matrixD N) *
      (jonesRMatrix N)ᵀ * (1 ⊗ₖ (matrixD N)⁻¹) * ((matrixW N)⁻¹ ⊗ₖ (matrixW N)⁻¹) := by
  rw [transformedJonesRMatrix, transformRMatrix.eq_transpose_printed, Matrix.transpose_transpose]

end ColoredJones.transformedJonesRMatrix
