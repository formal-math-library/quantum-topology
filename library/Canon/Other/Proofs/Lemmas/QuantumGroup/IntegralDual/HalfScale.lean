import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The factor of an exponent on the roots of a word

For exponents on the letters of a word in the simple roots, the product of the symbols
`(qᵣ², qᵣ²)_{nᵣ}`: the factor between divided powers and their duals.

## Main definitions

* `Canon.NegativeHalf.halfScale`: the product of the q-Pochhammer symbols of an exponent.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.NegativeHalf

/-- The product of the symbols `(qᵣ², qᵣ²)_{nᵣ}` over the roots of a word. -/
def halfScale {I : Type*} (D : CartanDatum I) {w : List I} (n : Fin w.length → ℕ) : ℤ[T;T⁻¹] :=
  ∏ r, qPochhammer (T (2 * D.d (w.get r) : ℤ)) (n r)

end Canon.NegativeHalf

end
