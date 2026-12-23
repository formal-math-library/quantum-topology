/-
The basis of the monomials in the q-Weyl algebra.
-/
import Canon.Lemmas.Links3.QHolonomic.WeylFiltration

/-!
# The monomial basis of the `q`-Weyl algebra

In the `q`-Weyl algebra every product of generators can be brought into the normal order, first the
`Q i` and then the `E i`, at the cost of a power of `q`.  The normally ordered monomials
`Q ^ a * E ^ b` (`Published3.QWeyl.monomial`) form a basis of the algebra.

## Main definitions

* `Published3.QWeyl.monomialBasis`: the basis formed by the monomials.
-/

namespace Published3

namespace QWeyl

/-- The **monomial basis** of the `q`-Weyl algebra `A_r` of `r` variables over the commutative ring
`R`: the monomials `Q ^ a * E ^ b`, for all pairs `(a, b)` of exponent vectors, form a basis of
`A_r` as a module over `R`.

See more: standard textbooks -/
noncomputable def monomialBasis {R : Type*} [CommRing R] (q : R) (ι : Type*) [Fintype ι] :
    Module.Basis ((ι → ℕ) × (ι → ℕ)) R (QHolonomic.QWeylAlgebra R q ι) :=
  .mk (v := fun p => monomial q p.1 p.2) (linearIndependent_monomial q) (span_range_monomial q).ge

end QWeyl

end Published3
