import Canon.Lemmas.Links2.NilHecke.ArtinBasis

/-!
# The Artin basis

The polynomials in `n` variables are a free module over the symmetric ones, with the staircase
monomials as a basis.

## Main definitions

* `Published2.NilHecke.staircaseBasis k n`: this basis.
-/

noncomputable section

open MvPolynomial

namespace Published2.NilHecke

/-- The basis of the polynomials in `n` variables, as a module over the symmetric polynomials, that
consists of the staircase monomials `x_1^{b_1} ⋯ x_n^{b_n}`, `b_t ≤ n - t`.

See more: khovanov-qi-approach-categorification-some p.30
See more: khovanov-qi-approach-categorification-some p.28
Convention: any ring of coefficients, the source's being a field. -/
def staircaseBasis (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (staircase n) (symmetricSubalgebra (Fin n) k) (MvPolynomial (Fin n) k) :=
  .mk (linearIndependent_staircase k n) (top_le_span_staircase k n)

end Published2.NilHecke
