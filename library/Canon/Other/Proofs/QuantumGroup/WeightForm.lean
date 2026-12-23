import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The invariant form on the weight lattice

The invariant form of a Cartan datum extends from the root lattice to the weight lattice with
rational values. Divided by the greatest common divisor of the symmetrisers it does not depend on
their scale, and for a simple datum short roots then have squared length two. Its denominator `L`
is the root of the parameter that an R-matrix needs.

## Main definitions

* `Canon.CartanDatum.weightForm`: the form on weights in fundamental coordinates.
* `Canon.CartanDatum.weightDenominator`: the least `L` that makes the form integral.
* `Canon.CartanDatum.weightExponent`: the integer `L (λ | μ)`.
-/

noncomputable section

open Matrix

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The symmetrised Cartan matrix `(α_i | α_j)`, with rational entries. -/
def dotMatrix : Matrix I I ℚ := Matrix.of fun i j => (D.dot i j : ℚ)

/-- The greatest common divisor of the symmetrisers, which is one as soon as one of them is. -/
def symmetriserGcd : ℕ := Finset.univ.gcd D.d

/-- The invariant form `(λ | μ)` on the weight lattice, for which
`(α_i | α_j) = d i * a i j / g`, `g` the greatest common divisor of the symmetrisers.


-/
def weightForm (μ ν : I → ℤ) : ℚ :=
  open scoped Classical in
  ((fun i => (D.d i * μ i : ℚ)) ⬝ᵥ (D.dotMatrix⁻¹ *ᵥ fun i => (D.d i * ν i : ℚ))) /
    D.symmetriserGcd

/-- The least positive integer `L` such that `L (λ | μ)` is an integer for all weights `λ`, `μ`.


-/
def weightDenominator : ℕ :=
  sInf {L : ℕ | 0 < L ∧ ∀ μ ν : I → ℤ, ∃ n : ℤ, (L : ℚ) * D.weightForm μ ν = n}

/-- The exponent of `s` in the Cartan part of the R-matrix, where `s ^ L = q`: the integer
`L (λ | μ)`.


-/
def weightExponent (μ ν : I → ℤ) : ℤ :=
  ((D.weightDenominator : ℚ) * D.weightForm μ ν).num

end Canon.CartanDatum
