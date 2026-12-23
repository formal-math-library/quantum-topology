import Canon.RepresentationTheory.Hecke.Affine
import Canon.RepresentationTheory.Modular.LusztigConjecture
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section

open LaurentPolynomial

namespace GradedBasis

variable {κ S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] {𝒜 : ℤ → AddSubgroup S}
  {𝓜 : ℤ → AddSubgroup M}

/-- Fiebig's graded rank `rk M = Σ_i v^{−l_i}` of a graded free module `M ≅ ⊕_i S{l_i}` of finite
rank, with `S{l}_n = S_{l+n}` (generator in degree `−l`): in terms of a homogeneous basis `e_i` of
degrees `d_i`, `rk M = Σ_i v^{d_i}`. It is the opposite sign convention to `rk′ M = Σ_i v^{l_i}`
(`gradedRank`).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Remark 3.11, p. 12.
Catalogue: rt-not-graded-rank-rk-m. -/
def oppositeGradedRank [Fintype κ] (B : GradedBasis κ 𝒜 𝓜) : LaurentPolynomial ℤ :=
  ∑ i, T (B.degree i)

end GradedBasis

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The polynomials `a_x ∈ ℤ[v, v⁻¹]` (`x ∈ W`) of a sequence `s = (s_1, …, s_l)`: the
coefficients of the Bott–Samelson element `H(s) = H̲_{s_1} ⋯ H̲_{s_l}` (`H̲_s = H_s + v`,
`CoxeterSystem.klMonomial`) in the standard basis, `H(s) = Σ_x a_x H_x`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered, p. 18.
Catalogue: rt-def-polynomials-x. -/
def bottSamelsonCoeff (s : List B) (x : W) : ℤ[T;T⁻¹] :=
  cs.standardCoeff (cs.klMonomial s) x

end CoxeterSystem
