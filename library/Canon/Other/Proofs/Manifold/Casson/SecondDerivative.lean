import Mathlib.Algebra.Polynomial.Laurent

/-!
# The second derivative of a Laurent polynomial at one

The Casson surgery formula uses the value at `1` of the second derivative of the Alexander
polynomial. For a Laurent polynomial `∑ aᵢ tⁱ` it is the integer `∑ aᵢ i (i - 1)`.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- The value at `1` of the second formal derivative of an integer Laurent polynomial: for
`∑ aᵢ tⁱ` it is `∑ aᵢ i (i - 1)`.
-/
def secondDerivAtOne (p : ℤ[T;T⁻¹]) : ℤ :=
  p.coeff.sum fun i a => a * (i * (i - 1))

end Canon
