/-
The generating series of the complete homogeneous functions and of the power sums.
-/
import Canon.SymmetricFunction.PowerSum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Generating series of symmetric functions

Both series have their coefficients in the ring `R[h₁, h₂, …]` of symmetric functions in countably
many variables `x₁, x₂, …`.

## Main definitions

* `Published3.completeSymmetricSeries R`: the series `H(t) = ∑ h_n t ^ n`.
* `Published3.powerSumSymmetricSeries R`: the series `P(t) = ∑ p_n t ^ (n - 1)`.
-/

noncomputable section

namespace Published3

/-- The generating series `H(t) = ∑ h_n t ^ n`, `n ≥ 0`, of the complete homogeneous symmetric
functions, with `h₀ = 1`.  In the variables `x_i` it is the product of the `1 / (1 - x_i t)`.

See more: morton-manchon-geometrical-relations-plethysms p.8
Original citation: Macdonald, Symmetric Functions and Hall Polynomials.
See more: Grinberg, Reiner, Hopf algebras in combinatorics, arXiv:1409.8356, (2.4.1) -/
def completeSymmetricSeries (R : Type*) [CommRing R] : PowerSeries (MvPolynomial ℕ R) :=
  PowerSeries.mk fun n => SymmetricFunction.complete R n

/-- The generating series `P(t) = ∑ p_n t ^ (n - 1)`, `n ≥ 1`, of the power sums: the coefficient
of `t ^ n` is `p_(n + 1)`.  It is the logarithmic derivative of `H(t)`, and in the variables `x_i`
it is the sum of the `x_i / (1 - x_i t)`.

Original citation: Macdonald, Symmetric Functions and Hall Polynomials.
See more: Grinberg, Reiner, Hopf algebras in combinatorics, arXiv:1409.8356, (2.5.13) -/
def powerSumSymmetricSeries (R : Type*) [CommRing R] : PowerSeries (MvPolynomial ℕ R) :=
  PowerSeries.mk fun n => SymmetricFunction.powerSum R (n + 1)

end Published3
