import Canon.Cluster.GVector
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Weights of Laurent monomials with principal coefficients

The torus of `N°` acts on the cluster variety with principal coefficients, and every Laurent
monomial in the cluster variables and the coefficients of a seed is an eigenfunction.

## Main definition

* `Published3.Cluster.principalMonomialWeight ε`: the weight of a monomial, as a linear map of its
  exponents.
-/

namespace Published3.Cluster

/-- The **weight of a Laurent monomial with principal coefficients**: the linear map
`w (m, n) = m - p*(n)` from `M° ⊕ N` to `M°`. The monomial has the exponents `m i` at the cluster
variables `x i` and `n j` at the coefficients `t j` of the seed with the matrix `ε`, and its weight
is its degree when `x i` has the degree `f i` and `t j` the degree `-p*(e j)`.

See more: ghkk-canonical-bases-cluster p.69
See more: ghkk-canonical-bases-cluster p.71
See more: Fomin, Zelevinsky, Cluster algebras IV: Coefficients (2007), Section 6
Convention: no frozen indices; `M°` has the coordinates of the basis `f i` and `N` those of the basis `e j`, and `ε j i = {e j, e i} * d i`, as for `Cluster.IsGVector`. -/
def principalMonomialWeight {κ : Type*} [Fintype κ] [DecidableEq κ] (ε : Matrix κ κ ℤ) :
    (κ ⊕ κ → ℤ) →ₗ[ℤ] κ → ℤ :=
  Fintype.linearCombination ℤ (_root_.Cluster.principalWeight ε)

end Published3.Cluster
