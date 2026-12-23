/-
How the generators move past the diagonal part of the R-matrix.
-/
import Canon.QuantumGroup.SmallSlTwo

/-!
# The diagonal part of `R_ζ`

Moving a power of `E` or `F` in one factor past `D = ℓ⁻¹ ∑ ζ^(2ab) K^a ⊗ K^b` multiplies the other
factor by the same power of `K` or `K⁻¹`: only the summation index is shifted.

## Main results

* `QuantumGroup.SmallSlTwo.E_pow_mul_diagonal`, `QuantumGroup.SmallSlTwo.F_pow_mul_diagonal`.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace SmallSlTwo

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- A sum over a full period does not see a shift by one. -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h : f ℓ = f 0) :
    ∑ b ∈ Finset.range ℓ, f (b + 1) = ∑ b ∈ Finset.range ℓ, f b := by
  cases ℓ with
  | zero => simp
  | succ m => rw [Finset.sum_range_succ, Finset.sum_range_succ' f, h]

/-- The double sum of the diagonal part, without the factor `ℓ⁻¹`. -/
def diagonalSum : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ :=
  ∑ a ∈ Finset.range ℓ, ∑ b ∈ Finset.range ℓ,
    (ζ : k) ^ (2 * a * b) • ((K ζ ℓ ^ a) ⊗ₜ[k] (K ζ ℓ ^ b))

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

omit hodd in
/-- `(E ⊗ 1) D = D (E ⊗ K)` and its mirror. -/
theorem E_mul_diagonalSum :
    (E ζ ℓ ⊗ₜ[k] 1) * diagonalSum ζ ℓ = diagonalSum ζ ℓ * (E ζ ℓ ⊗ₜ[k] K ζ ℓ) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] E ζ ℓ) * diagonalSum ζ ℓ =
        diagonalSum ζ ℓ * (K ζ ℓ ⊗ₜ[k] E ζ ℓ) := by
  constructor
  · simp only [diagonalSum, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, K_pow_mul_E, ← smul_tmul', smul_smul,
      ← pow_succ, ← pow_mul, ← pow_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans (sum_range_shift ℓ
      (fun b => (ζ : k) ^ (2 * a * b) • ((E ζ ℓ * K ζ ℓ ^ a) ⊗ₜ[k] (K ζ ℓ ^ b))) ?_).symm
      (Finset.sum_congr rfl fun b _ => ?_)
    · rw [mul_zero, pow_zero, K_pow, mul_comm (2 * a), pow_mul, hζ.out.pow_eq_one, one_pow,
        pow_zero]
    · show _ = _
      ring_nf
  · simp only [diagonalSum, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, K_pow_mul_E, tmul_smul, smul_smul,
      ← pow_succ, ← pow_mul, ← pow_add]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Eq.trans (sum_range_shift ℓ
      (fun a => (ζ : k) ^ (2 * a * b) • ((K ζ ℓ ^ a) ⊗ₜ[k] (E ζ ℓ * K ζ ℓ ^ b))) ?_).symm
      (Finset.sum_congr rfl fun a _ => ?_)
    · rw [mul_zero, zero_mul, pow_zero, K_pow, show 2 * ℓ * b = ℓ * (2 * b) by ring, pow_mul,
        hζ.out.pow_eq_one, one_pow, pow_zero]
    · show _ = _
      ring_nf

/-- `(F ⊗ 1) D = D (F ⊗ K⁻¹)` and its mirror. -/
theorem F_mul_diagonalSum :
    (F ζ ℓ ⊗ₜ[k] 1) * diagonalSum ζ ℓ = diagonalSum ζ ℓ * (F ζ ℓ ⊗ₜ[k] (K ζ ℓ ^ (ℓ - 1))) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] F ζ ℓ) * diagonalSum ζ ℓ =
        diagonalSum ζ ℓ * ((K ζ ℓ ^ (ℓ - 1)) ⊗ₜ[k] F ζ ℓ) := by
  have h2 : ((ζ : k) ^ 2) ≠ 0 := pow_ne_zero _ ζ.ne_zero
  constructor
  · have h : (F ζ ℓ ⊗ₜ[k] 1) * diagonalSum ζ ℓ * ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] K ζ ℓ) =
        diagonalSum ζ ℓ * (F ζ ℓ ⊗ₜ[k] 1) := by
      simp only [diagonalSum, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_pow_mul_F, ← smul_tmul',
        smul_smul, ← pow_succ]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (sum_range_shift ℓ
        (fun b => ((ζ : k) ^ (2 * a * b) * ((((ζ : k) ^ 2)⁻¹) ^ a)) •
          ((F ζ ℓ * K ζ ℓ ^ a) ⊗ₜ[k] (K ζ ℓ ^ b))) ?_)
      · simp only [mul_add, mul_one, pow_add, pow_mul, inv_pow]
        rw [mul_inv_cancel_right₀ (pow_ne_zero _ h2)]
      · rw [mul_zero, pow_zero, K_pow, mul_comm (2 * a), pow_mul, hζ.out.pow_eq_one, one_pow,
          pow_zero]
    have h' := congrArg (· * ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (K ζ ℓ ^ (ℓ - 1)))) h
    simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_K_pow,
      ← Algebra.TensorProduct.one_def] at h'
    exact h'
  · have h : ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] F ζ ℓ) * diagonalSum ζ ℓ *
        (K ζ ℓ ⊗ₜ[k] (1 : SmallSlTwo ζ ℓ)) =
        diagonalSum ζ ℓ * ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] F ζ ℓ) := by
      simp only [diagonalSum, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_pow_mul_F, tmul_smul,
        smul_smul, ← pow_succ]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (sum_range_shift ℓ
        (fun a => ((ζ : k) ^ (2 * a * b) * ((((ζ : k) ^ 2)⁻¹) ^ b)) •
          ((K ζ ℓ ^ a) ⊗ₜ[k] (F ζ ℓ * K ζ ℓ ^ b))) ?_)
      · simp only [mul_add, add_mul, mul_one, pow_add, pow_mul, inv_pow]
        rw [mul_inv_cancel_right₀ (pow_ne_zero _ h2)]
      · rw [mul_zero, zero_mul, pow_zero, K_pow, show 2 * ℓ * b = ℓ * (2 * b) by ring, pow_mul,
          hζ.out.pow_eq_one, one_pow, pow_zero]
    have h' := congrArg (· * ((K ζ ℓ ^ (ℓ - 1)) ⊗ₜ[k] (1 : SmallSlTwo ζ ℓ))) h
    simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K_mul_K_pow,
      ← Algebra.TensorProduct.one_def] at h'
    exact h'

omit hodd hζ in
/-- A relation `x d = d y` passes to powers. -/
theorem pow_mul_of_mul_eq {A : Type*} [Monoid A] {x y d : A} (h : x * d = d * y) (i : ℕ) :
    x ^ i * d = d * y ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

omit hodd in
/-- `(E^i ⊗ 1) D = D (E^i ⊗ K^i)` and `(1 ⊗ E^i) D = D (K^i ⊗ E^i)`. -/
theorem E_pow_mul_diagonal (c : k) (i : ℕ) :
    ((E ζ ℓ ^ i) ⊗ₜ[k] 1) * (c • diagonalSum ζ ℓ) =
        (c • diagonalSum ζ ℓ) * ((E ζ ℓ ^ i) ⊗ₜ[k] (K ζ ℓ ^ i)) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (E ζ ℓ ^ i)) * (c • diagonalSum ζ ℓ) =
        (c • diagonalSum ζ ℓ) * ((K ζ ℓ ^ i) ⊗ₜ[k] (E ζ ℓ ^ i)) := by
  have h1 := pow_mul_of_mul_eq (E_mul_diagonalSum ζ ℓ).1 i
  have h2 := pow_mul_of_mul_eq (E_mul_diagonalSum ζ ℓ).2 i
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow] at h1 h2
  exact ⟨by rw [mul_smul_comm, smul_mul_assoc, h1], by rw [mul_smul_comm, smul_mul_assoc, h2]⟩

/-- `(F^i ⊗ 1) D = D (F^i ⊗ K^(-i))` and `(1 ⊗ F^i) D = D (K^(-i) ⊗ F^i)`. -/
theorem F_pow_mul_diagonal (c : k) (i : ℕ) :
    ((F ζ ℓ ^ i) ⊗ₜ[k] 1) * (c • diagonalSum ζ ℓ) =
        (c • diagonalSum ζ ℓ) * ((F ζ ℓ ^ i) ⊗ₜ[k] ((K ζ ℓ ^ (ℓ - 1)) ^ i)) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (F ζ ℓ ^ i)) * (c • diagonalSum ζ ℓ) =
        (c • diagonalSum ζ ℓ) * (((K ζ ℓ ^ (ℓ - 1)) ^ i) ⊗ₜ[k] (F ζ ℓ ^ i)) := by
  have h1 := pow_mul_of_mul_eq (F_mul_diagonalSum ζ ℓ).1 i
  have h2 := pow_mul_of_mul_eq (F_mul_diagonalSum ζ ℓ).2 i
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow] at h1 h2
  exact ⟨by rw [mul_smul_comm, smul_mul_assoc, h1], by rw [mul_smul_comm, smul_mul_assoc, h2]⟩

end SmallSlTwo

end QuantumGroup

end
