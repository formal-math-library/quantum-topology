import Canon.Algebra.LaurentDerivative

noncomputable section

namespace LaurentPolynomial

open scoped LaurentPolynomial

variable {R : Type*} [Ring R]

/-- The derivative of the monomial `r T^n` is `(n r) T^{n-1}`, for every `n ∈ ℤ`.
See more: Meilhan, Borromean surgery formula for the Casson invariant, §2.1, Theorem 2.1, pdf p. 2.

Catalogue: qt-def-invariant-satisfying-casson-s-surgery-formula. -/
theorem derivative_single (n : ℤ) (r : R) :
    derivative (AddMonoidAlgebra.single n r : R[T;T⁻¹]) =
      AddMonoidAlgebra.single (n - 1) (n • r) := by
  rw [derivative, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
    LinearMap.smul_apply, AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.smul_single]

/-- The derivative of `T^n` is `n T^{n-1}`, for every `n ∈ ℤ`.
See more: Meilhan, Borromean surgery formula for the Casson invariant, §2.1, Theorem 2.1, pdf p. 2.

Catalogue: qt-def-invariant-satisfying-casson-s-surgery-formula. -/
theorem derivative_T (n : ℤ) : derivative (T n : R[T;T⁻¹]) = n • T (n - 1) := by
  simp only [T, derivative_single, AddMonoidAlgebra.smul_single]

end LaurentPolynomial
