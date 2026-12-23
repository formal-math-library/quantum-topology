import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Mathlib.LinearAlgebra.TensorProduct.Matrix

namespace AkutsuDeguchiOhtsukiJonesFamilyExample

open TensorProduct Matrix
open scoped Kronecker

variable (K : Type*) [Field K]

/-- The plane `V = K²`. -/
abbrev V : Type _ := Fin 2 → K

/-- The standard basis of `K²`. -/
noncomputable abbrev bV : Module.Basis (Fin 2) K (V K) := Pi.basisFun K (Fin 2)

/-- The tensor basis `e_i ⊗ e_j` of `V ⊗ V`. -/
noncomputable abbrev bVV : Module.Basis (Fin 2 × Fin 2) K (V K ⊗[K] V K) :=
  (bV K).tensorProduct (bV K)

/-- The tensor basis of `V ⊗ (V ⊗ V)`. -/
noncomputable abbrev bVVV :
    Module.Basis (Fin 2 × Fin 2 × Fin 2) K (V K ⊗[K] (V K ⊗[K] V K)) :=
  (bV K).tensorProduct (bVV K)

/-- The tensor basis of `(V ⊗ V) ⊗ V`. -/
noncomputable abbrev bVVV' :
    Module.Basis ((Fin 2 × Fin 2) × Fin 2) K ((V K ⊗[K] V K) ⊗[K] V K) :=
  (bVV K).tensorProduct (bV K)

variable {K}

/-- The elementary matrix `E_{ij}` (`e_j ↦ e_i`) of `K²`. -/
def elemMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) K := single i j 1

/-- The matrix of `M ⊗ id` on `V ⊗ (V ⊗ V)`, transported along the associator: the entry at
`(i, j, k), (i', j', k')` is `M (i, j) (i', j')` if `k = k'`, and `0` otherwise. -/
def oneMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) K :=
  Matrix.of fun x y => M (x.1, x.2.1) (y.1, y.2.1) * (1 : Matrix (Fin 2) (Fin 2) K) x.2.2 y.2.2

/-- The matrix of `id ⊗ M` on `V ⊗ (V ⊗ V)`. -/
def twoMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) K :=
  (1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ M

/-- The matrix of the Jones R-matrix at `t = q^{1/4}`: `t` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`,
`t - t⁻³` on `e₀ ⊗ e₁`, and `t⁻¹` at the two places that exchange `e₀ ⊗ e₁` and `e₁ ⊗ e₀`. -/
def jonesMat (t : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  t • (elemMat 0 0 ⊗ₖ elemMat 0 0) + t • (elemMat 1 1 ⊗ₖ elemMat 1 1) +
    (t - t⁻¹ ^ 3) • (elemMat 0 0 ⊗ₖ elemMat 1 1) + t⁻¹ • (elemMat 1 0 ⊗ₖ elemMat 0 1) +
    t⁻¹ • (elemMat 0 1 ⊗ₖ elemMat 1 0)

/-- The matrix of the inverse: `t⁻¹` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, `t` at the two exchanging
places, and `t⁻¹ - t³` on `e₁ ⊗ e₀`. -/
def jonesInvMat (t : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  t⁻¹ • (elemMat 0 0 ⊗ₖ elemMat 0 0) + t⁻¹ • (elemMat 1 1 ⊗ₖ elemMat 1 1) +
    t • (elemMat 1 0 ⊗ₖ elemMat 0 1) + t • (elemMat 0 1 ⊗ₖ elemMat 1 0) +
    (t⁻¹ - t ^ 3) • (elemMat 1 1 ⊗ₖ elemMat 0 0)

/-- `jonesInvMat t` is a right inverse of `jonesMat t` for `t ≠ 0`. -/
lemma jonesMat_mul_jonesInvMat (t : Kˣ) : jonesMat (t : K) * jonesInvMat (t : K) = 1 := by
  have ht := t.ne_zero
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [jonesMat, jonesInvMat, elemMat, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.single_apply]
  field_simp
  ring

/-- `jonesInvMat t` is a left inverse of `jonesMat t` for `t ≠ 0`. -/
lemma jonesInvMat_mul_jonesMat (t : Kˣ) : jonesInvMat (t : K) * jonesMat (t : K) = 1 := by
  have ht := t.ne_zero
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [jonesMat, jonesInvMat, elemMat, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.single_apply]
  field_simp
  ring

/-- The Jones R-matrix at `t = q^{1/4}`, `t ≠ 0`, as an automorphism of `K² ⊗ K²`. -/
noncomputable def jonesFamilyR (t : Kˣ) : V K ⊗[K] V K ≃ₗ[K] V K ⊗[K] V K :=
  Matrix.toLinOfInv (bVV K) (bVV K) (jonesMat_mul_jonesInvMat t) (jonesInvMat_mul_jonesMat t)

/-- The matrix of `jonesFamilyR t` is `jonesMat t`. -/
lemma toMatrix_jonesFamilyR (t : Kˣ) :
    LinearMap.toMatrix (bVV K) (bVV K) (jonesFamilyR t).toLinearMap = jonesMat (t : K) := by
  rw [show (jonesFamilyR t).toLinearMap = toLin (bVV K) (bVV K) (jonesMat (t : K)) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The matrix of the inverse of `jonesFamilyR t` is `jonesInvMat t`. -/
lemma toMatrix_jonesFamilyR_symm (t : Kˣ) :
    LinearMap.toMatrix (bVV K) (bVV K) (jonesFamilyR t).symm.toLinearMap =
      jonesInvMat (t : K) := by
  rw [show (jonesFamilyR t).symm.toLinearMap = toLin (bVV K) (bVV K) (jonesInvMat (t : K)) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The matrix of the inverse associator `V ⊗ (V ⊗ V) ≃ (V ⊗ V) ⊗ V` is a permutation of the
identity matrix. -/
lemma toMatrix_assoc_symm :
    LinearMap.toMatrix (bVVV K) (bVVV' K)
        (TensorProduct.assoc K (V K) (V K) (V K)).symm.toLinearMap =
      (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) K).submatrix _root_.id
        (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨⟨i, j⟩, k⟩ ⟨i', j', k'⟩
  simp only [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    submatrix_apply, Matrix.one_apply, id_eq, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;>
    simp [h1, h2, h3, eq_comm]

/-- The matrix of `f ⊗ id` on `V ⊗ (V ⊗ V)`, transported along the associator, is
`oneMat M_f`. -/
lemma toMatrix_conj_rTensor (f : Module.End K (V K ⊗[K] V K)) :
    LinearMap.toMatrix (bVVV K) (bVVV K)
        ((TensorProduct.assoc K (V K) (V K) (V K)).conj (f.rTensor (V K))) =
      oneMat (LinearMap.toMatrix (bVV K) (bVV K) f) := by
  rw [LinearEquiv.conj_apply, LinearMap.toMatrix_comp (bVVV K) (bVVV' K) (bVVV K),
    LinearMap.toMatrix_comp (bVVV' K) (bVVV' K) (bVVV K), TensorProduct.toMatrix_assoc,
    toMatrix_assoc_symm, LinearMap.rTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id]
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.one_submatrix_mul, Matrix.mul_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, oneMat, Matrix.of_apply,
    id_eq, Equiv.prodAssoc_symm_apply, Function.comp_apply]
  fin_cases k <;> fin_cases k' <;> fin_cases i' <;> fin_cases j' <;> simp [Matrix.one_apply]

/-- The matrix of `id ⊗ f` on `V ⊗ (V ⊗ V)` is `twoMat M_f`. -/
lemma toMatrix_lTensor (f : Module.End K (V K ⊗[K] V K)) :
    LinearMap.toMatrix (bVVV K) (bVVV K) (f.lTensor (V K)) =
      twoMat (LinearMap.toMatrix (bVV K) (bVV K) f) := by
  rw [LinearMap.lTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id, twoMat]

/-- An automorphism `R` of `K² ⊗ K²` is a Yang–Baxter operator exactly when its matrix `M`
satisfies the Yang–Baxter equation on `8 × 8` matrices. -/
theorem isYangBaxterOperator_iff_toMatrix (R : V K ⊗[K] V K ≃ₗ[K] V K ⊗[K] V K) :
    IsYangBaxterOperator R ↔
      oneMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          twoMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          oneMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) =
        twoMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          oneMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) *
          twoMat (LinearMap.toMatrix (bVV K) (bVV K) R.toLinearMap) := by
  unfold IsYangBaxterOperator
  rw [← (LinearMap.toMatrix (bVVV K) (bVVV K)).injective.eq_iff]
  simp only [LinearMap.toMatrix_mul, toMatrix_conj_rTensor, toMatrix_lTensor]

/-- The entries of `jonesMat t`, in closed form. -/
lemma jonesMat_apply (t : K) (x y : Fin 2 × Fin 2) :
    jonesMat t x y =
      if x = y then (if x = (0, 0) ∨ x = (1, 1) then t else if x = (0, 1) then t - t⁻¹ ^ 3 else 0)
      else if (x = (0, 1) ∧ y = (1, 0)) ∨ (x = (1, 0) ∧ y = (0, 1)) then t⁻¹ else 0 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [jonesMat, elemMat, Matrix.kroneckerMap_apply]

/-- The left side `(R ⊗ id)(id ⊗ R)(R ⊗ id)` of the Yang–Baxter equation on `8 × 8` matrices. -/
def ybeLHS (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) K :=
  oneMat M * twoMat M * oneMat M

/-- The right side `(id ⊗ R)(R ⊗ id)(id ⊗ R)` of the Yang–Baxter equation on `8 × 8` matrices. -/
def ybeRHS (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) K :=
  twoMat M * oneMat M * twoMat M

/-- The Yang–Baxter equation for `jonesMat t`, row `e₀ ⊗ e₀ ⊗ e₀`. -/
lemma ybe_row_000 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (0, 0, 0) y = ybeRHS (jonesMat (t : K)) (0, 0, 0) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `jonesMat t`, row `e₀ ⊗ e₀ ⊗ e₁`. -/
lemma ybe_row_001 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (0, 0, 1) y = ybeRHS (jonesMat (t : K)) (0, 0, 1) y := by
  have ht := t.ne_zero
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]
  field_simp
  ring

/-- The Yang–Baxter equation for `jonesMat t`, row `e₀ ⊗ e₁ ⊗ e₀`. -/
lemma ybe_row_010 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (0, 1, 0) y = ybeRHS (jonesMat (t : K)) (0, 1, 0) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `jonesMat t`, row `e₀ ⊗ e₁ ⊗ e₁`. -/
lemma ybe_row_011 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (0, 1, 1) y = ybeRHS (jonesMat (t : K)) (0, 1, 1) y := by
  have ht := t.ne_zero
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]
  field_simp
  ring

/-- The Yang–Baxter equation for `jonesMat t`, row `e₁ ⊗ e₀ ⊗ e₀`. -/
lemma ybe_row_100 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (1, 0, 0) y = ybeRHS (jonesMat (t : K)) (1, 0, 0) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `jonesMat t`, row `e₁ ⊗ e₀ ⊗ e₁`. -/
lemma ybe_row_101 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (1, 0, 1) y = ybeRHS (jonesMat (t : K)) (1, 0, 1) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `jonesMat t`, row `e₁ ⊗ e₁ ⊗ e₀`. -/
lemma ybe_row_110 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (1, 1, 0) y = ybeRHS (jonesMat (t : K)) (1, 1, 0) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `jonesMat t`, row `e₁ ⊗ e₁ ⊗ e₁`. -/
lemma ybe_row_111 (t : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    ybeLHS (jonesMat (t : K)) (1, 1, 1) y = ybeRHS (jonesMat (t : K)) (1, 1, 1) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [ybeLHS, ybeRHS, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneMat,
    twoMat, Matrix.of_apply, Matrix.kroneckerMap_apply, jonesMat_apply]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- For every field `K` and every `t ≠ 0`, the Jones R-matrix `R_t` (entries `t`, `t - t⁻³`,
`t⁻¹`) is a Yang–Baxter operator on `K² ⊗ K²`: the equation is checked entry by entry on
`8 × 8` matrices as an identity of Laurent polynomials in `t`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem isYangBaxterOperator_jonesFamilyR (t : Kˣ) : IsYangBaxterOperator (jonesFamilyR t) := by
  rw [isYangBaxterOperator_iff_toMatrix, toMatrix_jonesFamilyR]
  ext ⟨i, j, k⟩ y
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ybe_row_000 t y
  · exact ybe_row_001 t y
  · exact ybe_row_010 t y
  · exact ybe_row_011 t y
  · exact ybe_row_100 t y
  · exact ybe_row_101 t y
  · exact ybe_row_110 t y
  · exact ybe_row_111 t y

/-- `R_t` is never a scalar: it sends `e₁ ⊗ e₀` to `t⁻¹ e₀ ⊗ e₁`, and `t⁻¹ ≠ 0`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem jonesFamilyR_ne_smul_one (t : Kˣ) (c : K) : (jonesFamilyR t).toLinearMap ≠ c • 1 := by
  intro h
  have h1 := congrArg (fun f => LinearMap.toMatrix (bVV K) (bVV K) f (0, 1) (1, 0)) h
  simp only [toMatrix_jonesFamilyR, map_smul, LinearMap.toMatrix_one, Matrix.smul_apply] at h1
  simp [jonesMat, elemMat, Matrix.kroneckerMap_apply] at h1

/-- Off `t² = 1`, `R_t` is not its own inverse: the entry at `e₀ ⊗ e₀` is `t` in `R_t` and `t⁻¹`
in `R_t⁻¹`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem jonesFamilyR_ne_symm (t : Kˣ) (ht : (t : K) ^ 2 ≠ 1) :
    jonesFamilyR t ≠ (jonesFamilyR t).symm := by
  intro h
  have h1 := congrArg (fun f : V K ⊗[K] V K ≃ₗ[K] V K ⊗[K] V K =>
    LinearMap.toMatrix (bVV K) (bVV K) f.toLinearMap (0, 0) (0, 0)) h
  simp only [toMatrix_jonesFamilyR, toMatrix_jonesFamilyR_symm] at h1
  simp [jonesMat, jonesInvMat, elemMat, Matrix.kroneckerMap_apply] at h1
  apply ht
  have h0 := t.ne_zero
  field_simp at h1
  linear_combination h1

/-- The matrix of the same shape as `jonesMat t` with the middle entry `x` in place of `t - t⁻³`:
`t` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, `x` on `e₀ ⊗ e₁`, and `t⁻¹` at the two exchanging places. -/
def shapeMat (t x : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = b then (if a = (0, 0) ∨ a = (1, 1) then t else if a = (0, 1) then x else 0)
    else if (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1)) then t⁻¹ else 0

/-- The inverse of `shapeMat t x`: `t⁻¹` on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, `t` at the two exchanging
places, and `-x t²` on `e₁ ⊗ e₀`. -/
def shapeInvMat (t x : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = b then (if a = (0, 0) ∨ a = (1, 1) then t⁻¹ else if a = (1, 0) then -x * t ^ 2 else 0)
    else if (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1)) then t else 0

/-- `shapeInvMat t x` is a right inverse of `shapeMat t x` for `t ≠ 0`. -/
lemma shapeMat_mul_shapeInvMat (t : Kˣ) (x : K) :
    shapeMat (t : K) x * shapeInvMat (t : K) x = 1 := by
  have ht := t.ne_zero
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [shapeMat, shapeInvMat, Matrix.mul_apply, Fintype.sum_prod_type]
  field_simp
  ring

/-- `shapeInvMat t x` is a left inverse of `shapeMat t x` for `t ≠ 0`. -/
lemma shapeInvMat_mul_shapeMat (t : Kˣ) (x : K) :
    shapeInvMat (t : K) x * shapeMat (t : K) x = 1 := by
  have ht := t.ne_zero
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [shapeMat, shapeInvMat, Matrix.mul_apply, Fintype.sum_prod_type]
  field_simp
  ring

/-- The automorphism of `K² ⊗ K²` with matrix `shapeMat t x`. -/
noncomputable def shapeR (t : Kˣ) (x : K) : V K ⊗[K] V K ≃ₗ[K] V K ⊗[K] V K :=
  Matrix.toLinOfInv (bVV K) (bVV K) (shapeMat_mul_shapeInvMat t x) (shapeInvMat_mul_shapeMat t x)

/-- The matrix of `shapeR t x` is `shapeMat t x`. -/
lemma toMatrix_shapeR (t : Kˣ) (x : K) :
    LinearMap.toMatrix (bVV K) (bVV K) (shapeR t x).toLinearMap = shapeMat (t : K) x := by
  rw [show (shapeR t x).toLinearMap = toLin (bVV K) (bVV K) (shapeMat (t : K) x) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The near miss: an automorphism of the same shape as `R_t` whose middle entry `x` is neither
`0` nor `t - t⁻³` is not a Yang–Baxter operator. On `e₀ ⊗ e₁ ⊗ e₁` the two sides of the equation
have the coefficients `t x² + t⁻² x` and `t² x` at `e₀ ⊗ e₁ ⊗ e₁`, which agree only for `x = 0`
or `x = t - t⁻³`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem not_isYangBaxterOperator_shapeR (t : Kˣ) (x : K) (hx0 : x ≠ 0)
    (hx : x ≠ (t : K) - (t : K)⁻¹ ^ 3) : ¬ IsYangBaxterOperator (shapeR t x) := by
  have ht := t.ne_zero
  rw [isYangBaxterOperator_iff_toMatrix, toMatrix_shapeR]
  intro h
  have h1 := congrFun (congrFun h (0, 1, 1)) (0, 1, 1)
  simp [shapeMat, oneMat, twoMat, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at h1
  apply hx
  have h2 : x * ((t : K) * x - ((t : K) ^ 2 - (t : K)⁻¹ ^ 2)) = 0 := by
    linear_combination h1
  have h3 := (mul_eq_zero.mp h2).resolve_left hx0
  field_simp at h3 ⊢
  linear_combination h3

/-- At `t = 2` over `ℚ` the middle entry `t - t⁻³` of `R_t` is `15/8`.
Catalogue: qt-def-yang-baxter-operator. -/
theorem jonesMat_two_middle : jonesMat (2 : ℚ) (0, 1) (0, 1) = 15 / 8 := by
  simp [jonesMat, elemMat, Matrix.kroneckerMap_apply]
  norm_num

/-- `s² ≠ 1` for `s = exp(π√-1/3)`, the `s` of the module at `N = 3`. -/
theorem sPow_three_sq_ne_one : AkutsuDeguchiOhtsuki.sPow 3 1 ^ 2 ≠ 1 := by
  intro h
  rw [AkutsuDeguchiOhtsuki.sPow, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  push_cast at hn
  have h2 : (2 * Real.pi * Complex.I : ℂ) * (1 - 3 * n) = 0 := by linear_combination 3 * hn
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : (1 : ℂ) = 3 * n := by
    have := (mul_eq_zero.mp h2).resolve_left hne
    linear_combination this
  have h4 : (1 : ℤ) = 3 * n := by exact_mod_cast h3
  omega

/-- Over `ℂ`, at `t = s = exp(π√-1/3)`, the Jones R-matrix is a Yang–Baxter operator on
`ℂ² ⊗ ℂ²` that is not its own inverse.
Catalogue: qt-def-yang-baxter-operator. -/
theorem exists_isYangBaxterOperator_ne_symm_complex :
    ∃ R : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
      IsYangBaxterOperator R ∧ R ≠ R.symm :=
  ⟨jonesFamilyR (Units.mk0 (AkutsuDeguchiOhtsuki.sPow 3 1) (Complex.exp_ne_zero _)),
    isYangBaxterOperator_jonesFamilyR _, jonesFamilyR_ne_symm _ sPow_three_sq_ne_one⟩

end AkutsuDeguchiOhtsukiJonesFamilyExample
