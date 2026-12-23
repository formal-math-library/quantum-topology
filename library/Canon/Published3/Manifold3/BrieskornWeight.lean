import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The weights of a Brieskorn polynomial

## Main definition

* `Published3.brieskornWeight p`: the weights of the variables of `z₀^p₀ + ⋯ + zₙ^pₙ`.
-/

namespace Published3

/-- The **weights of the Brieskorn polynomial** `z₀^p₀ + ⋯ + zₙ^pₙ`: the weight of the variable `zᵢ`
is the product of the exponents of the other variables.  With these weights all monomials have the
degree `p₀ ⋯ pₙ`, so that the polynomial is weighted homogeneous.

Original citation: Milnor, On the 3-dimensional Brieskorn manifolds M(p,q,r).
See more: standard notion (Haney and Mark, Cylindrical contact homology of 3-dimensional Brieskorn manifolds,
arXiv:1910.07114, Section 1, after Theorem 1.2 (after Milnor, 1975)) -/
def brieskornWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, p j

end Published3
