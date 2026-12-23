import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Mathlib.LinearAlgebra.TensorProduct.Matrix

open TensorProduct Matrix
open scoped Kronecker

namespace AkutsuDeguchiOhtsukiJonesExample

/-- The space `W = ℚ²`. -/
abbrev W : Type := Fin 2 → ℚ

/-- The standard basis of `W`. -/
noncomputable abbrev bW : Module.Basis (Fin 2) ℚ W := Pi.basisFun ℚ (Fin 2)

/-- The tensor basis `e_i ⊗ e_j` of `W ⊗ W`. -/
noncomputable abbrev bWW : Module.Basis (Fin 2 × Fin 2) ℚ (W ⊗[ℚ] W) := bW.tensorProduct bW

/-- The tensor basis of `W ⊗ (W ⊗ W)`. -/
noncomputable abbrev bWWW : Module.Basis (Fin 2 × Fin 2 × Fin 2) ℚ (W ⊗[ℚ] (W ⊗[ℚ] W)) :=
  bW.tensorProduct bWW

/-- The tensor basis of `(W ⊗ W) ⊗ W`. -/
noncomputable abbrev bWWW' : Module.Basis ((Fin 2 × Fin 2) × Fin 2) ℚ ((W ⊗[ℚ] W) ⊗[ℚ] W) :=
  bWW.tensorProduct bW

/-- The elementary matrix `E_{ij}` (`e_j ↦ e_i`) of `ℚ²`. -/
def elemMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ := single i j 1

/-- The `4 × 4` matrix with `2` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, the entry `x` on `e₀ ⊗ e₁`, and
`1/2` at the two places that exchange `e₀ ⊗ e₁` and `e₁ ⊗ e₀`. -/
def heckeMat (x : ℚ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  (2 : ℚ) • (elemMat 0 0 ⊗ₖ elemMat 0 0) + (2 : ℚ) • (elemMat 1 1 ⊗ₖ elemMat 1 1) +
    x • (elemMat 0 0 ⊗ₖ elemMat 1 1) + (1 / 2 : ℚ) • (elemMat 1 0 ⊗ₖ elemMat 0 1) +
    (1 / 2 : ℚ) • (elemMat 0 1 ⊗ₖ elemMat 1 0)

/-- The inverse of `heckeMat x`: `1/2` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, `2` at the two exchanging
places, and `-4x` on `e₁ ⊗ e₀`. -/
def heckeInvMat (x : ℚ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  (1 / 2 : ℚ) • (elemMat 0 0 ⊗ₖ elemMat 0 0) + (1 / 2 : ℚ) • (elemMat 1 1 ⊗ₖ elemMat 1 1) +
    (2 : ℚ) • (elemMat 1 0 ⊗ₖ elemMat 0 1) + (2 : ℚ) • (elemMat 0 1 ⊗ₖ elemMat 1 0) -
    (4 * x) • (elemMat 1 1 ⊗ₖ elemMat 0 0)

/-- The permutation matrix of the associator `(W ⊗ W) ⊗ W ≃ W ⊗ (W ⊗ W)` in the tensor bases. -/
def assocMat : Matrix (Fin 2 × Fin 2 × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℚ :=
  (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℚ).submatrix _root_.id
    (Equiv.prodAssoc _ _ _)

/-- The matrix of `M ⊗ id` on `W ⊗ (W ⊗ W)`, transported along the associator. -/
def oneMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℚ :=
  assocMat * (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) * assocMatᵀ

/-- The matrix of `id ⊗ M` on `W ⊗ (W ⊗ W)`. -/
def twoMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℚ :=
  (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ M

/-- `heckeInvMat (15/8)` is a right inverse of `heckeMat (15/8)`. -/
lemma heckeMat_mul_heckeInvMat_jones : heckeMat (15 / 8) * heckeInvMat (15 / 8) = 1 := by
  decide +kernel

/-- `heckeInvMat (15/8)` is a left inverse of `heckeMat (15/8)`. -/
lemma heckeInvMat_mul_heckeMat_jones : heckeInvMat (15 / 8) * heckeMat (15 / 8) = 1 := by
  decide +kernel

/-- `heckeInvMat 1` is a right inverse of `heckeMat 1`. -/
lemma heckeMat_mul_heckeInvMat_near : heckeMat 1 * heckeInvMat 1 = 1 := by
  decide +kernel

/-- `heckeInvMat 1` is a left inverse of `heckeMat 1`. -/
lemma heckeInvMat_mul_heckeMat_near : heckeInvMat 1 * heckeMat 1 = 1 := by
  decide +kernel

/-- The associator's permutation matrix times its transpose is `1`. -/
lemma assocMat_mul_transpose : assocMat * assocMatᵀ = 1 := by decide +kernel

/-- The Jones R-matrix at `q^{1/4} = 2`, as an automorphism of `W ⊗ W`: the entries are
`q^{1/4} = 2`, `q^{1/4} - q^{-3/4} = 15/8` and `q^{-1/4} = 1/2`. -/
noncomputable def jonesR : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W :=
  Matrix.toLinOfInv bWW bWW heckeMat_mul_heckeInvMat_jones heckeInvMat_mul_heckeMat_jones

/-- The near miss: the same shape with the entry `15/8` replaced by `1`; still an automorphism
of `W ⊗ W`. -/
noncomputable def nearR : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W :=
  Matrix.toLinOfInv bWW bWW heckeMat_mul_heckeInvMat_near heckeInvMat_mul_heckeMat_near

/-- The matrix of `jonesR` is `heckeMat (15/8)`. -/
lemma toMatrix_jonesR : LinearMap.toMatrix bWW bWW jonesR.toLinearMap = heckeMat (15 / 8) := by
  rw [show jonesR.toLinearMap = toLin bWW bWW (heckeMat (15 / 8)) from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of the inverse of `jonesR` is `heckeInvMat (15/8)`. -/
lemma toMatrix_jonesR_symm :
    LinearMap.toMatrix bWW bWW jonesR.symm.toLinearMap = heckeInvMat (15 / 8) := by
  rw [show jonesR.symm.toLinearMap = toLin bWW bWW (heckeInvMat (15 / 8)) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The matrix of `nearR` is `heckeMat 1`. -/
lemma toMatrix_nearR : LinearMap.toMatrix bWW bWW nearR.toLinearMap = heckeMat 1 := by
  rw [show nearR.toLinearMap = toLin bWW bWW (heckeMat 1) from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of the associator `(W ⊗ W) ⊗ W ≃ W ⊗ (W ⊗ W)` is `assocMat`. -/
lemma toMatrix_assoc' :
    LinearMap.toMatrix bWWW' bWWW (TensorProduct.assoc ℚ W W W).toLinearMap = assocMat :=
  TensorProduct.toMatrix_assoc bW bW bW

/-- The matrix of the inverse associator is the transpose of `assocMat`. -/
lemma toMatrix_assoc_symm :
    LinearMap.toMatrix bWWW bWWW' (TensorProduct.assoc ℚ W W W).symm.toLinearMap = assocMatᵀ := by
  have h : LinearMap.toMatrix bWWW bWWW' (TensorProduct.assoc ℚ W W W).symm.toLinearMap *
      assocMat = 1 := by
    rw [← toMatrix_assoc', ← LinearMap.toMatrix_comp bWWW' bWWW bWWW',
      ← LinearMap.toMatrix_id bWWW']
    exact congrArg _ (LinearMap.ext fun x => (TensorProduct.assoc ℚ W W W).symm_apply_apply x)
  calc LinearMap.toMatrix bWWW bWWW' (TensorProduct.assoc ℚ W W W).symm.toLinearMap
      = LinearMap.toMatrix bWWW bWWW' (TensorProduct.assoc ℚ W W W).symm.toLinearMap *
          (assocMat * assocMatᵀ) := by rw [assocMat_mul_transpose, Matrix.mul_one]
    _ = assocMatᵀ := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The matrix of `f ⊗ id` on `W ⊗ (W ⊗ W)`, transported along the associator, is
`oneMat M_f`. -/
lemma toMatrix_conj_rTensor (f : Module.End ℚ (W ⊗[ℚ] W)) :
    LinearMap.toMatrix bWWW bWWW ((TensorProduct.assoc ℚ W W W).conj (f.rTensor W)) =
      oneMat (LinearMap.toMatrix bWW bWW f) := by
  rw [LinearEquiv.conj_apply, LinearMap.toMatrix_comp bWWW bWWW' bWWW,
    LinearMap.toMatrix_comp bWWW' bWWW' bWWW, toMatrix_assoc', toMatrix_assoc_symm,
    LinearMap.rTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id, oneMat]

/-- The matrix of `id ⊗ f` on `W ⊗ (W ⊗ W)` is `twoMat M_f`. -/
lemma toMatrix_lTensor (f : Module.End ℚ (W ⊗[ℚ] W)) :
    LinearMap.toMatrix bWWW bWWW (f.lTensor W) = twoMat (LinearMap.toMatrix bWW bWW f) := by
  rw [LinearMap.lTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id, twoMat]

/-- An automorphism `R` of `W ⊗ W` is a Yang–Baxter operator exactly when its matrix `M`
satisfies the Yang–Baxter equation on `8 × 8` matrices. -/
theorem isYangBaxterOperator_iff_toMatrix (R : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W) :
    IsYangBaxterOperator R ↔
      oneMat (LinearMap.toMatrix bWW bWW R.toLinearMap) *
          twoMat (LinearMap.toMatrix bWW bWW R.toLinearMap) *
          oneMat (LinearMap.toMatrix bWW bWW R.toLinearMap) =
        twoMat (LinearMap.toMatrix bWW bWW R.toLinearMap) *
          oneMat (LinearMap.toMatrix bWW bWW R.toLinearMap) *
          twoMat (LinearMap.toMatrix bWW bWW R.toLinearMap) := by
  unfold IsYangBaxterOperator
  rw [← (LinearMap.toMatrix bWWW bWWW).injective.eq_iff]
  simp only [LinearMap.toMatrix_mul, toMatrix_conj_rTensor, toMatrix_lTensor]

/-- The Jones R-matrix at `q^{1/4} = 2` is a Yang–Baxter operator on `ℚ² ⊗ ℚ²`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem isYangBaxterOperator_jonesR : IsYangBaxterOperator jonesR := by
  rw [isYangBaxterOperator_iff_toMatrix, toMatrix_jonesR]
  decide +kernel

/-- The Jones R-matrix is not a scalar: no `c` has `R = c · id`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem jonesR_ne_smul_one (c : ℚ) : jonesR.toLinearMap ≠ c • 1 := by
  intro h
  have h1 := congrArg (fun f => LinearMap.toMatrix bWW bWW f (0, 1) (1, 0)) h
  simp only [toMatrix_jonesR, map_smul, LinearMap.toMatrix_one, Matrix.smul_apply] at h1
  rw [Matrix.one_apply_ne (by decide), smul_zero,
    show heckeMat (15 / 8) (0, 1) (1, 0) = 1 / 2 by decide +kernel] at h1
  norm_num at h1

/-- The Jones R-matrix is not an involution: `R ∘ R ≠ id`. In particular it is not the flip.
Catalogue: qt-def-yang-baxter-operator. -/
theorem jonesR_mul_self_ne_one : jonesR.toLinearMap * jonesR.toLinearMap ≠ 1 := by
  intro h
  have h1 := congrArg (LinearMap.toMatrix bWW bWW) h
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_one, toMatrix_jonesR] at h1
  revert h1
  decide +kernel

/-- The trace of the Jones R-matrix at `q^{1/4} = 2` is `2 + 2 + 15/8 = 47/8`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem trace_jonesR : LinearMap.trace ℚ (W ⊗[ℚ] W) jonesR.toLinearMap = 47 / 8 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ bWW, toMatrix_jonesR]
  decide +kernel

/-- The skein relation `q^{1/4} R - q^{-1/4} R⁻¹ = (q^{1/2} - q^{-1/2}) id` at `q^{1/4} = 2`:
`2 R - (1/2) R⁻¹ = (15/4) id`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem jonesR_skein :
    (2 : ℚ) • jonesR.toLinearMap - (1 / 2 : ℚ) • jonesR.symm.toLinearMap = (15 / 4 : ℚ) • 1 := by
  have hM : (2 : ℚ) • heckeMat (15 / 8) - (1 / 2 : ℚ) • heckeInvMat (15 / 8) =
      (15 / 4 : ℚ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) := by
    decide +kernel
  show (2 : ℚ) • toLin bWW bWW (heckeMat (15 / 8)) -
    (1 / 2 : ℚ) • toLin bWW bWW (heckeInvMat (15 / 8)) = _
  have h : toLin bWW bWW ((2 : ℚ) • heckeMat (15 / 8) - (1 / 2 : ℚ) • heckeInvMat (15 / 8)) =
      (2 : ℚ) • toLin bWW bWW (heckeMat (15 / 8)) -
        (1 / 2 : ℚ) • toLin bWW bWW (heckeInvMat (15 / 8)) := by
    simp only [map_sub, map_smul]
  rw [← h, hM, map_smul, toLin_one]
  rfl

/-- The near miss: the automorphism of `ℚ² ⊗ ℚ²` of the same shape as the Jones R-matrix, with
the entry `15/8` replaced by `1`, is not a Yang–Baxter operator.
Catalogue: qt-def-yang-baxter-operator. -/
theorem not_isYangBaxterOperator_nearR : ¬ IsYangBaxterOperator nearR := by
  rw [isYangBaxterOperator_iff_toMatrix, toMatrix_nearR]
  decide +kernel

end AkutsuDeguchiOhtsukiJonesExample
