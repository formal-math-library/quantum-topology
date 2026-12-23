import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Twisted bialgebras

A graded twisted bialgebra over `ℤ[q, q⁻¹]` is graded by `ℕ[I]`, is an algebra and a coalgebra,
and its comultiplication is multiplicative once the product of the tensor square is twisted by
powers of `q` given by the form of a Cartan datum.
-/

noncomputable section

namespace Canon

open TensorProduct
open LaurentPolynomial (T)

variable {I : Type*} (D : CartanDatum I) {A : Type*} [AddCommGroup A]
  [Module (LaurentPolynomial ℤ) A]

/-- An `ℕ[I]`-graded twisted bialgebra over `ℤ[q, q⁻¹]`: an associative unital product and a
coassociative counital comultiplication, both preserving the grading, such that the comultiplication
respects products for the product
`(x₁ ⊗ x₂)(x₁' ⊗ x₂') = q ^ -(|x₂|·|x₁'|) • (x₁ x₁' ⊗ x₂ x₂')` on the tensor square.



-/
structure IsTwistedBialgebra (grade : (I →₀ ℕ) → Submodule (LaurentPolynomial ℤ) A)
    (mul : A →ₗ[LaurentPolynomial ℤ] A →ₗ[LaurentPolynomial ℤ] A) (one : A)
    (comul : A →ₗ[LaurentPolynomial ℤ] A ⊗[LaurentPolynomial ℤ] A) : Prop where
  grade_independent : iSupIndep grade
  grade_top : ⨆ ν, grade ν = ⊤
  mul_mem : ∀ ⦃μ ν x y⦄, x ∈ grade μ → y ∈ grade ν → mul x y ∈ grade (μ + ν)
  one_mem : one ∈ grade 0
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  comul_mem : ∀ ⦃ν x⦄, x ∈ grade ν → comul x ∈
    Submodule.span (LaurentPolynomial ℤ)
      {t | ∃ μ μ', μ + μ' = ν ∧ ∃ a ∈ grade μ, ∃ b ∈ grade μ', a ⊗ₜ b = t}
  comul_assoc : ∀ x, TensorProduct.assoc (LaurentPolynomial ℤ) A A A (comul.rTensor A (comul x)) =
    comul.lTensor A (comul x)
  exists_counit : ∃ ε : A →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ,
    (∀ ⦃ν x⦄, ν ≠ 0 → x ∈ grade ν → ε x = 0) ∧ ε one = 1 ∧ (∀ x y, ε (mul x y) = ε x * ε y) ∧
      (∀ x, TensorProduct.lid (LaurentPolynomial ℤ) A (ε.rTensor A (comul x)) = x) ∧
      ∀ x, TensorProduct.rid (LaurentPolynomial ℤ) A (ε.lTensor A (comul x)) = x
  comul_one : comul one = one ⊗ₜ one
  comul_mul : ∃ M : A ⊗[LaurentPolynomial ℤ] A →ₗ[LaurentPolynomial ℤ]
      A ⊗[LaurentPolynomial ℤ] A →ₗ[LaurentPolynomial ℤ] A ⊗[LaurentPolynomial ℤ] A,
    (∀ ⦃μ₁ μ₂ ν₁ ν₂ x₁ x₂ y₁ y₂⦄, x₁ ∈ grade μ₁ → x₂ ∈ grade μ₂ → y₁ ∈ grade ν₁ → y₂ ∈ grade ν₂ →
      M (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂) =
        (T (-D.form (μ₂.mapRange Nat.cast Nat.cast_zero) (ν₁.mapRange Nat.cast Nat.cast_zero)) :
            LaurentPolynomial ℤ) • (mul x₁ y₁ ⊗ₜ mul x₂ y₂)) ∧
      ∀ x y, comul (mul x y) = M (comul x) (comul y)

end Canon
