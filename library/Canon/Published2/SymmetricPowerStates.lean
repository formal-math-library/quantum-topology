/-
The monomial states of a given weight in a tensor product of symmetric powers.
-/
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fintype.Pi

/-!
# Weight states of a tensor product of symmetric powers

The symmetric power of degree `n` of the vector representation of `𝔤𝔩_N`, and its quantum version,
has a basis of monomials, given by vectors of `N` exponents with sum `n`.  A tensor product of such
symmetric powers has a basis of families of monomials, and the families with a given product are a
basis of a weight space.

## Main definitions

* `Published2.QuantumSymmetricPower.weightStates N n μ`: these families.
-/

namespace Published2.QuantumSymmetricPower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **states of weight `μ`** in the tensor product of the symmetric powers of degrees `n i` of
the vector representation in `N` variables: the families of monomials of these degrees whose
product is the monomial with the exponents `μ`. Their tensor products are the standard basis of the
weight space of weight `μ`. As matrices of exponents they are the matrices of natural numbers with
the row sums `n` and the column sums `μ`.

See more: standard textbooks
Convention: a monomial of degree `n` is the vector of its `N` exponents; `μ` is a weight of `𝔤𝔩_N`, and there are no states if its entries do not add up to the sum of the degrees. -/
def weightStates (N : ℕ) (n : ι → ℕ) (μ : Fin N → ℕ) :
    Finset (∀ i, Finset.finAntidiagonal N (n i)) :=
  Finset.univ.filter fun s => ∑ i, (s i : Fin N → ℕ) = μ

end Published2.QuantumSymmetricPower
