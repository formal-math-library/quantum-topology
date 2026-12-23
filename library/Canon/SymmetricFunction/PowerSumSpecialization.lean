/-
Specialisation of symmetric functions by the values of the power sums.
-/
import Canon.SymmetricFunction.PowerSum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Specialisation through power sums

Over the rational numbers the symmetric functions are the polynomials in the power sums, so a
homomorphism out of them is given by any sequence of values of the power sums.

## Main definitions

* `SymmetricFunction.specializePowerSum p`: the homomorphism with `p_k ↦ p k` for `k ≥ 1`.
-/

noncomputable section

namespace SymmetricFunction

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The values of the complete functions that Newton's recursion
`(k + 1) h_(k+1) = ∑ p_(i+1) h_(k-i)` gives from values `p` of the power sums. -/
def completeOfPowerSum (p : ℕ → K) : ℕ → K
  | 0 => 1
  | k + 1 => ((k : ℚ) + 1)⁻¹ • ∑ i : Fin (k + 1), p ((i : ℕ) + 1) * completeOfPowerSum p (k - i)

/-- Evaluation of symmetric functions with rational coefficients through their expansion in power
sums: the homomorphism of `ℚ`-algebras that sends the power sum `p_k` to `p k` for every `k ≥ 1`.

See more: lllz-mathematical-theory-topological p.10
See more: standard textbooks
Convention: the value p 0 plays no part; the homomorphism is given on the complete functions by Newton's recursion, which the rational coefficients solve. -/
def specializePowerSum (p : ℕ → K) : MvPolynomial ℕ ℚ →ₐ[ℚ] K :=
  MvPolynomial.aeval fun m => completeOfPowerSum p (m + 1)

end SymmetricFunction
