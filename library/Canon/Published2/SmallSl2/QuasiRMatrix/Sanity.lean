/-
Tests for the quasi-R-matrix of the small quantum group of sl₂.
-/
import Canon.Published2.SmallSl2.QuasiRMatrix
import Canon.QuantumGroup.SmallSlTwo.Witnesses.DiagonalPart
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix

/-!
# Tests for `Published2.SmallSl2.quasiRMatrix` and `Published2.SmallSl2.diagonalPart`

The universal R-matrix is the product of the two elements, which are invertible. The relations of
the diagonal part with `E` and `F` hold, and the quasi-R-matrix exchanges two coproducts. For
`ℓ = 3` some entries of both on the tensor square of the simple module of dimension `3` are
computed.
-/

namespace Published2.SmallSl2.QuasiRMatrixSanity

open TensorProduct QuantumGroup QuantumGroup.SmallSlTwo

section General

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- The universal R-matrix is the product `R_ζ = Θ_ζ D_ζ`. -/
theorem rMatrix_eq : rMatrix ζ ℓ = quasiRMatrix ζ ℓ * diagonalPart ζ ℓ := rfl

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

omit hodd in
/-- `(E^i ⊗ 1) D = D (E^i ⊗ K^i)` and `(1 ⊗ E^i) D = D (K^i ⊗ E^i)`. -/
theorem E_mul_diagonalPart (i : ℕ) :
    ((E ζ ℓ ^ i) ⊗ₜ[k] 1) * diagonalPart ζ ℓ =
        diagonalPart ζ ℓ * ((E ζ ℓ ^ i) ⊗ₜ[k] (K ζ ℓ ^ i)) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (E ζ ℓ ^ i)) * diagonalPart ζ ℓ =
        diagonalPart ζ ℓ * ((K ζ ℓ ^ i) ⊗ₜ[k] (E ζ ℓ ^ i)) :=
  E_pow_mul_diagonal ζ ℓ _ i

/-- `(F^i ⊗ 1) D = D (F^i ⊗ K^(-i))` and `(1 ⊗ F^i) D = D (K^(-i) ⊗ F^i)`. -/
theorem F_mul_diagonalPart (i : ℕ) :
    ((F ζ ℓ ^ i) ⊗ₜ[k] 1) * diagonalPart ζ ℓ =
        diagonalPart ζ ℓ * ((F ζ ℓ ^ i) ⊗ₜ[k] ((K ζ ℓ ^ (ℓ - 1)) ^ i)) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (F ζ ℓ ^ i)) * diagonalPart ζ ℓ =
        diagonalPart ζ ℓ * (((K ζ ℓ ^ (ℓ - 1)) ^ i) ⊗ₜ[k] (F ζ ℓ ^ i)) :=
  F_pow_mul_diagonal ζ ℓ _ i

/-- The quasi-R-matrix and the diagonal part are invertible. -/
theorem isUnit : IsUnit (quasiRMatrix ζ ℓ) ∧ IsUnit (diagonalPart ζ ℓ) := by
  have : Module.Finite k (SmallSlTwo ζ ℓ) := module_finite ζ ℓ
  have : IsNoetherianRing (SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ) :=
    IsNoetherianRing.of_finite k _
  have h := (isUniversalRMatrix ζ ℓ).isUnit
  rw [rMatrix_eq] at h
  exact IsUnit.mul_iff.1 h

omit hodd hζ in
/-- The diagonal part commutes with `K^i ⊗ K^j`. -/
private theorem commute_diagonalPart (i j : ℕ) :
    Commute ((K ζ ℓ ^ i) ⊗ₜ[k] (K ζ ℓ ^ j)) (diagonalPart ζ ℓ) := by
  refine Commute.smul_right (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.smul_right ?_ _) _
  change _ ⊗ₜ[k] _ * _ ⊗ₜ[k] _ = _ ⊗ₜ[k] _ * _ ⊗ₜ[k] _
  simp only [Algebra.TensorProduct.tmul_mul_tmul, ← pow_add, add_comm]

/-- The quasi-R-matrix exchanges the opposite coproduct `Δᵒᵖ(E) = E ⊗ 1 + K ⊗ E` and the coproduct
with `K⁻¹` in the place of `K`. -/
theorem quasiRMatrix_mul_E :
    quasiRMatrix ζ ℓ * (E ζ ℓ ⊗ₜ[k] 1 + (K ζ ℓ ^ (ℓ - 1)) ⊗ₜ[k] E ζ ℓ) =
      (E ζ ℓ ⊗ₜ[k] 1 + K ζ ℓ ⊗ₜ[k] E ζ ℓ) * quasiRMatrix ζ ℓ := by
  refine (isUnit ζ ℓ).2.mul_right_cancel ?_
  have h := (isUniversalRMatrix ζ ℓ).mul_comul (E ζ ℓ)
  have h1 := (E_mul_diagonalPart ζ ℓ 1).1
  have h2 := (E_mul_diagonalPart ζ ℓ 1).2
  have h3 := (commute_diagonalPart ζ ℓ (ℓ - 1) 0).eq
  rw [pow_one, pow_one] at h1 h2
  rw [pow_zero] at h3
  have h4 : (K ζ ℓ ^ (ℓ - 1)) ⊗ₜ[k] E ζ ℓ * diagonalPart ζ ℓ =
      diagonalPart ζ ℓ * ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] E ζ ℓ) := by
    calc (K ζ ℓ ^ (ℓ - 1)) ⊗ₜ[k] E ζ ℓ * diagonalPart ζ ℓ
        = (K ζ ℓ ^ (ℓ - 1)) ⊗ₜ[k] 1 * (1 ⊗ₜ[k] E ζ ℓ * diagonalPart ζ ℓ) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = diagonalPart ζ ℓ * ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] E ζ ℓ) := by
          rw [h2, ← mul_assoc, h3, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, K_pow_mul_K,
            one_mul]
  rw [rMatrix_eq, comul_E, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul] at h
  rw [mul_assoc, add_mul, h1, h4, ← mul_add, ← mul_assoc, h, add_comm (K ζ ℓ ⊗ₜ[k] E ζ ℓ),
    mul_assoc]

/-- The same for `F`. -/
theorem quasiRMatrix_mul_F :
    quasiRMatrix ζ ℓ * (F ζ ℓ ⊗ₜ[k] K ζ ℓ + 1 ⊗ₜ[k] F ζ ℓ) =
      (F ζ ℓ ⊗ₜ[k] (K ζ ℓ ^ (ℓ - 1)) + 1 ⊗ₜ[k] F ζ ℓ) * quasiRMatrix ζ ℓ := by
  refine (isUnit ζ ℓ).2.mul_right_cancel ?_
  have h := (isUniversalRMatrix ζ ℓ).mul_comul (F ζ ℓ)
  have h1 := (F_mul_diagonalPart ζ ℓ 1).1
  have h2 := (F_mul_diagonalPart ζ ℓ 1).2
  have h3 := (commute_diagonalPart ζ ℓ 0 1).eq
  rw [pow_one, pow_one] at h1 h2
  rw [pow_zero, pow_one] at h3
  have h4 : F ζ ℓ ⊗ₜ[k] K ζ ℓ * diagonalPart ζ ℓ =
      diagonalPart ζ ℓ * (F ζ ℓ ⊗ₜ[k] (1 : SmallSlTwo ζ ℓ)) := by
    calc F ζ ℓ ⊗ₜ[k] K ζ ℓ * diagonalPart ζ ℓ
        = (1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] K ζ ℓ * (F ζ ℓ ⊗ₜ[k] 1 * diagonalPart ζ ℓ) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = diagonalPart ζ ℓ * (F ζ ℓ ⊗ₜ[k] (1 : SmallSlTwo ζ ℓ)) := by
          rw [h1, ← mul_assoc, h3, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, K_mul_K_pow,
            one_mul]
  rw [rMatrix_eq, comul_F, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul] at h
  rw [mul_assoc, add_mul, h4, h2, ← mul_add, ← mul_assoc, h, add_comm (1 ⊗ₜ[k] F ζ ℓ), mul_assoc]

/-- With the diagonal part on the left the other factor of `R_ζ` is
`D⁻¹ Θ D = ∑ c_m F^m K^m ⊗ K^(-m) E^m`, for the coefficients `c_m` of `Θ`. -/
theorem rMatrix_eq_diagonalPart_mul : rMatrix ζ ℓ = diagonalPart ζ ℓ *
    ∑ m ∈ Finset.range ℓ, (((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) *
      QuantumGroup.qFactorial ζ m)) •
      ((F ζ ℓ ^ m * K ζ ℓ ^ m) ⊗ₜ[k] ((K ζ ℓ ^ (ℓ - 1)) ^ m * E ζ ℓ ^ m)) := by
  rw [rMatrix_eq, quasiRMatrix, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have h1 := (F_mul_diagonalPart ζ ℓ m).1
  have h2 := (E_mul_diagonalPart ζ ℓ m).2
  calc (F ζ ℓ ^ m) ⊗ₜ[k] (E ζ ℓ ^ m) * diagonalPart ζ ℓ
      = (F ζ ℓ ^ m) ⊗ₜ[k] 1 * (1 ⊗ₜ[k] (E ζ ℓ ^ m) * diagonalPart ζ ℓ) := by
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = _ := by
        rw [h2, ← mul_assoc, h1, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]

end General

section Three

variable {k : Type*} [Field k] (ζ : kˣ)

/-- Values at `ℓ = 3`, on the tensor square of the simple module `V_2` with basis `v_0, v_1, v_2`:
the entry of the quasi-R-matrix from `v_0 ⊗ v_1` to `v_1 ⊗ v_0` is `ζ - ζ²`, and the entry from
`v_0 ⊗ v_2` to `v_2 ⊗ v_0`, where the coefficient of `F² ⊗ E²` is seen, is `3 ζ²`. -/
theorem quasiRMatrix_three [Fact (Odd (3 : ℕ))] [hζ : Fact (IsPrimitiveRoot (ζ : k) 3)] :
    LinearMap.mul' k k (TensorProduct.map
        (LinearMap.proj (1 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (0 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (LinearMap.proj (0 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (1 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (quasiRMatrix ζ 3)) = (ζ : k) - (ζ : k) ^ 2 ∧
      LinearMap.mul' k k (TensorProduct.map
        (LinearMap.proj (2 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (0 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (LinearMap.proj (0 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (2 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (quasiRMatrix ζ 3)) = 3 * (ζ : k) ^ 2 := by
  have hp : IsPrimitiveRoot (ζ : k) 3 := Fact.out
  have hE : simpleRep ζ 3 2 (by norm_num) (E ζ 3) = Matrix.toLin' (eMatrix ζ 2) := by
    rw [simpleRep, AlgHom.comp_apply, lift_E]; rfl
  have hF : simpleRep ζ 3 2 (by norm_num) (F ζ 3) = Matrix.toLin' (fMatrix 2) := by
    rw [simpleRep, AlgHom.comp_apply, lift_F]; rfl
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hΦ : (ζ : k) ^ 2 + ζ + 1 = 0 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at h
    linear_combination h
  have hinv : (ζ : k)⁻¹ = (ζ : k) ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← hp.pow_eq_one]; ring)
  have hb2 : balancedInt ζ 2 = -1 := by
    have : balancedInt ζ 2 = (ζ : k) + (ζ : k)⁻¹ := by
      simp [balancedInt, show (2 : ℤ).sign = 1 from rfl, Finset.sum_range_succ]
    rw [this, hinv]
    linear_combination hΦ
  have hb1 : balancedInt ζ 1 = 1 := by simp [balancedInt]
  have hq : ∀ m, QuantumGroup.qFactorial ζ m = balancedFactorial ζ m := fun _ => rfl
  have hf : QuantumGroup.qFactorial ζ 2 = -1 ∧ QuantumGroup.qFactorial ζ 1 = 1 ∧
      QuantumGroup.qFactorial ζ 0 = 1 := by
    simp [hq, balancedFactorial, Finset.prod_range_succ, hb1, hb2]
  constructor
  · simp only [quasiRMatrix, map_sum, map_smul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
      LinearMap.applyₗ_apply_apply, hE, hF]
    simp [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, eMatrix, fMatrix, eWeight, hb1, hb2, hf.1, hf.2.1, hf.2.2, hinv]
  · simp only [quasiRMatrix, map_sum, map_smul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
      LinearMap.applyₗ_apply_apply, hE, hF]
    simp [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, eMatrix, fMatrix, eWeight, hb1, hb2, hf.1, hf.2.1, hf.2.2, hinv]
    rw [div_eq_iff (neg_ne_zero.2 h0)]
    linear_combination (ζ : k) ^ 2 * hΦ

/-- At `ℓ = 3` the diagonal part multiplies `v_0 ⊗ v_0` in `V_2 ⊗ V_2` by `ζ`. -/
theorem diagonalPart_three [Fact (Odd (3 : ℕ))] [hζ : Fact (IsPrimitiveRoot (ζ : k) 3)] :
    LinearMap.mul' k k (TensorProduct.map
        (LinearMap.proj (0 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (0 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (LinearMap.proj (0 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (0 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (diagonalPart ζ 3)) = ζ := by
  have hp : IsPrimitiveRoot (ζ : k) 3 := Fact.out
  have hK : simpleRep ζ 3 2 (by norm_num) (K ζ 3) = Matrix.toLin' (kMatrix ζ 2) := by
    rw [simpleRep, AlgHom.comp_apply, lift_K]; rfl
  have hΦ : (ζ : k) ^ 2 + ζ + 1 = 0 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at h
    linear_combination h
  have h3 : (3 : k) ≠ 0 := by
    intro h
    have : NeZero ((3 : ℕ) : k) := hp.neZero'
    exact this.out (by exact_mod_cast h)
  simp only [diagonalPart, map_sum, map_smul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
    LinearMap.applyₗ_apply_apply, hK]
  simp [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, Matrix.mulVec, dotProduct, kMatrix,
    Matrix.diagonal]
  rw [inv_mul_eq_iff_eq_mul₀ h3]
  linear_combination (1 - 4 * (ζ : k) + 5 * (ζ : k) ^ 2 - (ζ : k) ^ 3 - 2 * (ζ : k) ^ 4 +
    3 * (ζ : k) ^ 5 - 3 * (ζ : k) ^ 7 + 3 * (ζ : k) ^ 8 - (ζ : k) ^ 10 + (ζ : k) ^ 11 -
    (ζ : k) ^ 13 + (ζ : k) ^ 14) * hΦ

end Three

end Published2.SmallSl2.QuasiRMatrixSanity
