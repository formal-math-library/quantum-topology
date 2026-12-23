import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Staircase monomials

The monomials `x_1^{b_1} ⋯ x_n^{b_n}` with `b_t ≤ n - t`, whose exponents lie under a staircase.

## Main definitions

* `Published2.NilHecke.staircase n`: the exponents of these monomials.
* `Published2.NilHecke.staircaseSpan k n`: the polynomials which they span.
-/

noncomputable section

namespace Published2.NilHecke

/-- The exponents of the staircase monomials in `n` variables: the sequences `b` of natural numbers
with `b_t ≤ n - t` for `t = 1, …, n`.

See more: khovanov-qi-approach-categorification-some p.30
See more: lauda-categorification-quantum-sl2 p.16
Convention: the variables are numbered from `0`, so that `b_t ≤ n - (t + 1)`. -/
def staircase (n : ℕ) : Set (Fin n →₀ ℕ) :=
  {b | ∀ t : Fin n, b t ≤ n - (t + 1)}

/-- The polynomials `U_n` in `n` variables spanned by the staircase monomials.

See more: khovanov-qi-approach-categorification-some p.30
See more: lauda-categorification-quantum-sl2 p.16
Convention: any ring of coefficients, a field and the integers in the sources. -/
def staircaseSpan (k : Type*) [CommSemiring k] (n : ℕ) : Submodule k (MvPolynomial (Fin n) k) :=
  Submodule.span k ((fun b => MvPolynomial.monomial b 1) '' staircase n)

end Published2.NilHecke
