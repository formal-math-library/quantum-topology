import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The scalar product of symmetric functions

Over the rational numbers the symmetric functions of the variables `x₁, x₂, …` are the polynomials
in the power sums `p₁, p₂, …`, and those of several families of variables `xⁱ` are the polynomials
in the power sums of each family.  The standard scalar product makes the products of power sums
orthogonal and the Schur functions orthonormal.

## Main definitions

* `Published2.SymmetricFunction.hallProduct F G`: the scalar product `⟨F, G⟩`.
-/

noncomputable section

namespace Published2.SymmetricFunction

open scoped Nat

variable {ι K : Type*} [CommSemiring K]

/-- The *scalar product* `⟨F, G⟩` of symmetric functions, in which the products of power sums are
orthogonal and `p_λ = p_(λ₁) p_(λ₂) ⋯` has the square `⟨p_λ, p_λ⟩ = z_λ`, where
`z_λ = ∏ j ^ n_j n_j !` for a partition `λ` with `n_j` parts equal to `j`.

See more: gorsky-negut-refined-knot-invariants p.5
Convention: the variable with the index `(i, m)` stands for the power sum `p_(m+1)` of the family `i` of variables, and a product of power sums of several families has the product of their squares as its square; the source has one family.  The function `G` may have infinitely many terms. -/
def hallProduct (F : MvPolynomial (ι × ℕ) K) (G : MvPowerSeries (ι × ℕ) K) : K :=
  ∑ n ∈ F.support,
    F.coeff n * MvPowerSeries.coeff n G * (n.prod fun p e => (p.2 + 1) ^ e * e ! : ℕ)

end Published2.SymmetricFunction
