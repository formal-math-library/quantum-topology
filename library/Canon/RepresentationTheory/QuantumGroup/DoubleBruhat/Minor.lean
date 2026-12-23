import Canon.RepresentationTheory.QuantumGroup.DoubleBruhat.Basic
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.Skein.Cluster.FockGoncharov.Pinning
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Irreducible

noncomputable section

namespace DoubleWord

variable {I : Type*} {M : CoxeterMatrix I} {W : Type*} [Group W] (cs : CoxeterSystem M W)
  (i : DoubleWord I)

/-- `u_{≤k}(i) = ∏_{l = 1, …, k; ε(i_l) = -1} s_{|i_l|}`, `l` increasing; `k = 0` gives `e`,
the source's value for `k ∈ -[1, r]`.
See more: fock-goncharov-moduli-local-systems, p. 60, eqs. (5.4)-(5.5).
Catalogue: qt-def-subword-products-u-k-i-v-k-i-along-a-reduced-decomposition. -/
def prefixProdU (k : ℕ) : W :=
  (((i.take k).filter fun a => a.1 = -1).map fun a => cs.simple a.2).prod

/-- `v_{>k}(i) = ∏_{l = m, …, k + 1; ε(i_l) = +1} s_{|i_l|}`, `l` decreasing; `k = 0` gives
`v⁻¹` when `i` is a double word for `(u, v)`, the source's value for `k ∈ -[1, r]`.
See more: fock-goncharov-moduli-local-systems, p. 60, eqs. (5.4)-(5.5).
Catalogue: qt-def-subword-products-u-k-i-v-k-i-along-a-reduced-decomposition. -/
def suffixProdV (k : ℕ) : W :=
  (((i.drop k).filter fun a => a.1 = 1).map fun a => cs.simple a.2).reverse.prod

end DoubleWord
