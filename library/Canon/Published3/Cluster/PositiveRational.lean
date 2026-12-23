/-
Positive rational functions on a split torus, given on points.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Positive rational functions

A positive structure on a variety is an atlas of tori whose coordinate changes are positive: each
coordinate of one chart is a quotient of two sums of monomials in the coordinates of another.  A
moduli problem gives its coordinates over all fields at once, so a rational function is given here
by its values on the points of the torus over all fields of characteristic zero.

## Main definition

* `Published3.IsPositiveRational`: a function of the coordinates is a positive rational function.
-/

namespace Published3

/-- The function `f` of coordinates `x i`, `i : I`, is a **positive rational function** on the
torus. There are two non-zero polynomials `a` and `b`, all of whose coefficients are natural
numbers, with `f = a / b`: over every field of characteristic zero, at every point with all
coordinates different from `0`, the value of `f` is that of `a / b` if `b` does not vanish there.

See more: fock-goncharov-moduli-local-systems p.15
See more: fock-goncharov-cluster-ensembles p.3
Convention: a rational function on the torus is given by its values at points with coordinates in fields, of which only those in characteristic zero off the zeros of `b` count; polynomials stand for combinations of characters, whose common denominator cancels in the quotient; `I` may be infinite. -/
def IsPositiveRational {I : Type*} (f : ∀ (K : Type) [Field K], (I → K) → K) : Prop :=
  ∃ a b : MvPolynomial I ℕ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
    (∀ i, x i ≠ 0) → MvPolynomial.aeval x b ≠ 0 →
      f K x = MvPolynomial.aeval x a / MvPolynomial.aeval x b

end Published3
