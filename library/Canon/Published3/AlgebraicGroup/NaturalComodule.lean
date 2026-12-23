/-
The natural representation of a Frobenius kernel of the general linear group.
-/
import Canon.Lemmas.Links3.AlgebraicGroup.GLFrobeniusKernel
import Canon.Published3.AlgebraicGroup.GLFrobeniusKernel
import Canon.RingTheory.Coalgebra.Comodule

/-!
# The natural representation of a Frobenius kernel of the general linear group

The Frobenius kernels of the general linear group `GL_n` act on the column vectors of length `n`.
A representation of a group scheme is a comodule over its coordinate algebra.

## Main definition

* `Published3.GLFrobeniusKernel.naturalComodule k n p r`: this comodule.
-/

noncomputable section

open TensorProduct

namespace Published3

/-- The **natural representation** of the `r`-th Frobenius kernel of the general linear group: the
column vectors, as a right comodule over the coordinate algebra.  With the generic matrix `g` the
coaction sends the basis vector `e j` to `∑ i, e i ⊗ g i j`, which is the product of `g` with `e j`.

See more: standard notion (Ciappara, Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791, Section 2, Proposition 2.4) -/
def GLFrobeniusKernel.naturalComodule (k : Type*) [CommRing k] (n : Type*) [DecidableEq n]
    [Fintype n] (p r : ℕ) [CharP k p] [Fact p.Prime] :
    RightComodule k (GLFrobeniusKernel k n p r) (n → k) where
  coact := Fintype.linearCombination k fun j =>
    ∑ i, Pi.single i 1 ⊗ₜ GLFrobeniusKernel.entry k n p r i j
  coassoc := LinearMap.pi_ext' fun j => LinearMap.ext_ring <| by
    simpa [GLFrobeniusKernel.comul_entry, tmul_sum, sum_tmul] using Finset.sum_comm
  coact_counit := LinearMap.pi_ext' fun j => LinearMap.ext_ring <| by
    simp [GLFrobeniusKernel.counit_entry, Matrix.one_apply]

end Published3

end
