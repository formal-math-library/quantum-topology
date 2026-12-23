import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The quantum torus in two variables

The quantum torus `R⟨M^±1, L^±1⟩/(L M = q M L)` over a commutative ring `R` with a unit `q`. It acts
on functions of an integer `n`, the generator `L` by the shift of `n` and the generator `M` by the
multiplication by `q ^ n`. Its elements are the Laurent polynomials in `L` with coefficients that
are Laurent polynomials in `M`.

## Main definitions

* `Published2.QuantumTorus.TwoVariable R q`: the quantum torus, an `R`-algebra.
* `Published2.QuantumTorus.TwoVariable.L`, `Published2.QuantumTorus.TwoVariable.M`: its generators,
  as units.
* `Published2.QuantumTorus.TwoVariable.term q a k`: the element `a(M) L ^ k`.

The relation, the universal property and the uniqueness of the expansions `∑ a_k(M) L ^ k` are in
`Canon.Lemmas.Links2.QuantumTorus.TwoVariable`.
-/

namespace Published2.QuantumTorus

open scoped LaurentPolynomial

/-- The *quantum torus in two variables* over a commutative ring `R`, at a unit `q` of `R`: the
`R`-algebra with two invertible generators `L` and `M` and the relation `L M = q M L`.

It is the quantum torus of the lattice `ℤ × ℤ` with the form that sends `(a, b)` and `(c, d)` to
`a d`. The basis vector of `(a, b)` is the monomial `M ^ b L ^ a`.

See more: korinman-stated-skein-survey p.22 ; le-colored-jones-a-polynomial p.2
Convention: the parameter is the `q` of `L M = q M L`; the second source has `q = t ^ 2`. -/
@[implicit_reducible]
def TwoVariable (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  Skein.QuantumTorus R q
    ((AddMonoidHom.mul.comp (AddMonoidHom.fst ℤ ℤ)).compl₂ (AddMonoidHom.snd ℤ ℤ))
deriving Ring, Algebra R

namespace TwoVariable

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The generator `L` of the quantum torus in two variables, as a unit: the one that acts on
functions of an integer `n` as the shift of `n`.

See more: le-colored-jones-a-polynomial p.2 -/
noncomputable def L : (TwoVariable R q)ˣ :=
  Skein.QuantumTorus.eUnit q _ (1, 0)

/-- The generator `M` of the quantum torus in two variables, as a unit: the one that acts on
functions of an integer `n` as the multiplication by `q ^ n`.

See more: le-colored-jones-a-polynomial p.2 -/
noncomputable def M : (TwoVariable R q)ˣ :=
  Skein.QuantumTorus.eUnit q _ (0, 1)

/-- The element `a(M) L ^ k` of the quantum torus in two variables, for a Laurent polynomial `a`
over `R` and an integer `k`: the value of `a` at the unit `M`, times the power `k` of `L`. Every
element of the quantum torus is in exactly one way a finite sum `∑ a_k(M) L ^ k` of such elements.

See more: le-colored-jones-a-polynomial p.3
Convention: the coefficients stand on the left of the powers of `L`; the source has rational functions of `M` as coefficients, and those that are Laurent polynomials give the quantum torus itself. -/
noncomputable def term (a : R[T;T⁻¹]) (k : ℤ) : TwoVariable R q :=
  a.smeval (M q) * ((L q ^ k : (TwoVariable R q)ˣ) : TwoVariable R q)

end TwoVariable

end Published2.QuantumTorus
