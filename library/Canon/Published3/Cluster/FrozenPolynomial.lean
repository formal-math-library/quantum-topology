/-
The frozen variables of the bipartite seed as polynomials in cluster variables.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Frozen variables as polynomials in cluster variables

In the bipartite seed of Hernandez and Leclerc every exchangeable variable `x_i` has a frozen
variable `f_i` of its own, which occurs only in the exchange relation of `x_i`.  The exchange
relations express the frozen variables as polynomials in the cluster variables `x_i` and the new
variables `x'_i` of the neighbouring seeds, and the cluster algebra is the polynomial ring in the
variables `x_i` and `x'_i`.

## Main definition

* `Published3.Cluster.frozenPolynomial R A i`: the polynomial `x_i x'_i - ∏_{j ≠ i} x_j ^ (-a_ij)`.
-/

noncomputable section

open MvPolynomial

namespace Published3.Cluster

/-- The frozen variable `f_i` of the bipartite seed of Hernandez and Leclerc with the Cartan matrix
`A` as a **polynomial in the cluster variables** `x_j` of the seed and the new variables `x'_j` of
the neighbouring seeds: by the exchange relation it is `x_i x'_i - ∏_{j ≠ i} x_j ^ (-a_ij)`.

See more: hernandez-leclerc-cluster-algebras-quantum p.13
Convention: the variables `x_j` are the `X (.inl j)` and the `x'_j` the `X (.inr j)`. For any ring of coefficients, in the source `ℤ`, and any square integer matrix, positive entries off the diagonal counting as zero; the source has the Cartan matrix of a simply laced diagram. -/
def frozenPolynomial (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (i : I) : MvPolynomial (I ⊕ I) R :=
  X (.inl i) * X (.inr i) - ∏ j ∈ Finset.univ.erase i, X (.inl j) ^ (-A i j).toNat

end Published3.Cluster
