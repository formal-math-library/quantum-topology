/-
The product of formal sums of monomials of a quantum torus.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Products in the completions of a quantum torus

A quantum torus has one monomial `X a` for every element `a` of a lattice, and
`X a * X b = q ^ ω a b • X (a + b)`.  Its completions contain infinite sums of monomials, such as
the series in the monomials of a cone and their products with Laurent polynomials.  They are
multiplied by the same rule.

## Main definitions

* `Published3.QuantumTorus.formalProduct q ω f g`: the coefficients of the product of two sums with
  the coefficients `f` and `g`.
-/

namespace Published3.QuantumTorus

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L]

/-- The **product of two formal sums** `∑ a, f a • X a` and `∑ b, g b • X b` of monomials of the
quantum torus with the rule `X a * X b = q ^ ω a b • X (a + b)`, given by its coefficients: the
coefficient of `X c` is the sum of `q ^ ω a b * f a * g b` over all `a`, `b` with `a + b = c`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.9
See more: goncharov-shen-donaldson-thomas-trasnsformations p.34
Convention: in a completion of the quantum torus each coefficient is a sum with finitely many non-zero terms, as for two sums whose exponents lie in translates of the same strictly convex cone; a coefficient with infinitely many non-zero terms is given the value `0`. -/
noncomputable def formalProduct (q : Rˣ) (ω : L →+ L →+ ℤ) (f g : L → R) (c : L) : R :=
  ∑ᶠ a, ((q ^ ω a (c - a) : Rˣ) : R) * (f a * g (c - a))

end Published3.QuantumTorus
