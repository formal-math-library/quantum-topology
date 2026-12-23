/-
The quantum torus of a seed to a finite order.
-/
import Canon.Lemmas.Cluster.Scattering.TruncSeries
import Mathlib.Algebra.Category.Ring.Basic

/-!
# The quantum torus of a seed to a finite order

Scattering diagrams are built order by order, in quotients of a completed quantum torus by the terms
of high degree.

## Main definitions

* `Published3.Cluster.truncatedTorus B q N`: the quantum torus of the exchange matrix `B` to the
  order `N`, with the monomials `Published3.Cluster.truncatedTorus.monomial`.
-/

namespace Published3.Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The quantum torus of a seed with the exchange matrix `B` to the order `N`, for the quantum
parameter `q`. Its elements are the sums of monomials `X ^ n`, where `n` runs over the vectors of
non-negative integers at the exchangeable indices, and the monomials of degree greater than `N` are
`0`; here the degree of `n` is the sum of its entries. Monomials multiply by
`X ^ a * X ^ b = q ^ ⟨b, p*(a)⟩ X ^ (a + b)`, where `p*(a) = B a`.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
Convention: the exponent of `q` in the product of `X ^ a` and `X ^ b` is `⟨b, p*(a)⟩`; for a skew-symmetric `B` the other sign gives the opposite ring. -/
noncomputable def truncatedTorus (B : Matrix ι ex ℤ) {K : Type*} [Field K] (q : Kˣ) (N : ℕ) :
    RingCat :=
  RingCat.of (_root_.Cluster.Trunc B q N)

/-- The multiple `c X ^ a` of a monomial in the truncated quantum torus. -/
noncomputable def truncatedTorus.monomial (B : Matrix ι ex ℤ) {K : Type*} [Field K] (q : Kˣ) (N : ℕ)
    (a : ex →₀ ℕ) (c : K) : truncatedTorus B q N :=
  _root_.Cluster.Trunc.mk' (Finsupp.single a c)

end Published3.Cluster
