import Canon.RingTheory.Frobenius.Nakayama
import Canon.RingTheory.Frobenius.Nakayama.Sanity
import Mathlib.Data.Matrix.Basis

open TensorProduct Matrix

namespace QT.Witnesses.RingTheory.Frobenius.Nakayama

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [CommRing k]

/-- The comultiplication `Δ(x) = Σᵢⱼ x Eᵢⱼ ⊗ Eⱼᵢ` on `M_n(k)`. -/
def matrixComul : Matrix n n k →ₗ[k] Matrix n n k ⊗[k] Matrix n n k :=
  ∑ i, ∑ j, (TensorProduct.mk k _ _).flip (single j i (1 : k)) ∘ₗ
    LinearMap.mulRight k (single i j (1 : k))

theorem matrixComul_apply (x : Matrix n n k) :
    matrixComul x = ∑ i, ∑ j, (x * single i j (1 : k)) ⊗ₜ[k] single j i (1 : k) := by
  simp [matrixComul, LinearMap.sum_apply]

theorem single_mul_single' (a b i j : n) (c d : k) :
    single a b c * single i j d = if b = i then single a j (c * d) else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Matrix.single_mul_single_of_ne c a b i h d

omit [Fintype n] in
theorem single_tmul_single (a j b : n) (c : k) :
    single a j c ⊗ₜ[k] single j b (1 : k) = single a j (1 : k) ⊗ₜ[k] single j b c := by
  have h₁ : single a j c = c • single a j (1 : k) := by simp
  have h₂ : single j b c = c • single j b (1 : k) := by simp
  rw [h₁, h₂, smul_tmul]

theorem matrixComul_single (a b : n) (c : k) :
    matrixComul (single a b c) = ∑ j, single a j c ⊗ₜ[k] single j b (1 : k) := by
  simp [matrixComul_apply, single_mul_single', ite_tmul, Finset.sum_ite_irrel]

/-- The Casimir element `Ω = Σᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` satisfies `(y ⊗ 1) Ω = Ω (1 ⊗ y)`. -/
theorem casimir_comm (y : Matrix n n k) :
    ∑ i, ∑ j, (y * single i j (1 : k)) ⊗ₜ[k] single j i (1 : k) =
      ∑ i, ∑ j, single i j (1 : k) ⊗ₜ[k] (single j i (1 : k) * y) := by
  induction y using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    simp only [add_mul, mul_add, add_tmul, tmul_add, Finset.sum_add_distrib, hp, hq]
  | h_std_basis a b c =>
    simp [single_mul_single', ite_tmul, tmul_ite, Finset.sum_ite_irrel, single_tmul_single]

/-- `Δ` is coassociative. -/
theorem matrixComul_coassoc :
    (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (matrixComul (n := n) (k := k)).rTensor _ ∘ₗ
      matrixComul = matrixComul.lTensor _ ∘ₗ matrixComul := by
  refine LinearMap.ext fun x => ?_
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp only [map_add, hp, hq]
  | h_std_basis a b c =>
    simp only [LinearMap.comp_apply, matrixComul_single, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, sum_tmul, tmul_sum, LinearEquiv.coe_coe, assoc_tmul]
    exact Finset.sum_comm

/-- `Δ(xy) = (x ⊗ 1) Δ(y)`. -/
theorem matrixComul_mul_left (x y : Matrix n n k) :
    matrixComul (x * y) = (x ⊗ₜ[k] (1 : Matrix n n k)) * matrixComul y := by
  simp [matrixComul_apply, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- `Δ(xy) = Δ(x) (1 ⊗ y)`. -/
theorem matrixComul_mul_right (x y : Matrix n n k) :
    matrixComul (x * y) = matrixComul x * ((1 : Matrix n n k) ⊗ₜ[k] y) := by
  have h := congrArg ((x ⊗ₜ[k] (1 : Matrix n n k)) * ·) (casimir_comm y)
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  simp only [matrixComul_apply, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    mul_assoc, h]

/-- `m ∘ Δ = n · id`. -/
theorem mul'_matrixComul (x : Matrix n n k) :
    LinearMap.mul' k (Matrix n n k) (matrixComul x) = (Fintype.card n : k) • x := by
  simp [matrixComul_apply, mul_assoc, ← Finset.mul_sum, sum_single_one]
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- `(M_n(k), Δ)` is separable when `n` is invertible in the field `k`. -/
theorem matrixComul_isSeparable {K : Type*} [Field K] (h : (Fintype.card n : K) ≠ 0) :
    Algebra.IsSeparableFrobeniusComul K (Matrix n n K) matrixComul := by
  have hu : IsUnit (LinearMap.mul' K (Matrix n n K) (matrixComul 1)) := by
    rw [mul'_matrixComul, ← Algebra.algebraMap_eq_smul_one]
    exact (IsUnit.mk0 _ h).map _
  exact (NakayamaSanity.isSeparableFrobeniusComul_iff_isUnit (k := K) (A := Matrix n n K) _
    matrixComul_coassoc matrixComul_mul_left matrixComul_mul_right).2 hu

/-- The matrix algebra `M₂(ℚ)` with `Δ(x) = Σᵢⱼ x Eᵢⱼ ⊗ Eⱼᵢ`
(`Δ(E_ab) = Σⱼ E_aj ⊗ E_jb`) is a separable Frobenius algebra: `m ∘ Δ = 2 · id`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.1 (algebraic warm-up). -/
theorem matrixTwoComul_isSeparable :
    Algebra.IsSeparableFrobeniusComul ℚ (Matrix (Fin 2) (Fin 2) ℚ) matrixComul :=
  matrixComul_isSeparable (by norm_num)
