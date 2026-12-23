import Canon.Lemmas.Links2.NilHecke.StrandRelations
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Symmetric polynomials in the nilHecke algebra

The dots of the nilHecke algebra commute, so it contains the polynomials in them.  The symmetric
ones form its centre.

## Main definitions

* `Published2.NilHecke.ofPolynomial k n`: the polynomial ring inside the nilHecke algebra.
* `Published2.NilHecke.symmetricPolynomials k n`: the symmetric polynomials in the dots.
-/

noncomputable section

open NilHecke

namespace Published2.NilHecke

variable (k : Type*) [CommRing k] (n : ℕ)

open scoped IsMulCommutative in
/-- The homomorphism from the polynomial ring to the nilHecke algebra that takes the variable `x_i`
to the dot `x_i`. -/
def ofPolynomial : MvPolynomial (Fin n) k →ₐ[k] StrandAlgebra k n :=
  have : IsMulCommutative (Algebra.adjoin k (Set.range (dot (n := n) k))) :=
    Algebra.isMulCommutative_adjoin k <| by
      rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩
      exact dot_mul_dot k i i'
  (Algebra.adjoin k (Set.range (dot (n := n) k))).val.comp
    (MvPolynomial.aeval fun i => ⟨dot k i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- The symmetric polynomials in the dots of the nilHecke algebra.

See more: khovanov-lauda-i p.11
Convention: any ring of coefficients, the source's being the integers; over a domain they are the centre. -/
def symmetricPolynomials : Subalgebra k (StrandAlgebra k n) :=
  (MvPolynomial.symmetricSubalgebra (Fin n) k).map (ofPolynomial k n)

end Published2.NilHecke
