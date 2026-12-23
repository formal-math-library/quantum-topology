import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Lattice.Nat

/-!
# Quadratic quasi-polynomials

A quadratic quasi-polynomial is a function `n ↦ a(n) n² + b(n) n + c(n)` on the natural numbers
whose coefficient functions `a`, `b`, `c` are rational-valued and periodic with a common integral
period. The degrees of the coloured Jones polynomials of a knot are of this form for large `n`
(Garoufalidis), which is how Jones slopes and their linear terms enter the slope conjectures.

## Main definitions

* `QuadraticQuasiPolynomial`: the coefficient functions, with a common positive period.
* `QuadraticQuasiPolynomial.eval`: the value `a(n) n² + b(n) n + c(n)`.
* `QuadraticQuasiPolynomial.period`: the least common period of the coefficients.
-/

/-- A quadratic quasi-polynomial, given by its coefficient functions: three rational-valued
functions `a`, `b`, `c` on `ℕ` with a common positive period. It stands for the function
`n ↦ a n * n ^ 2 + b n * n + c n`, see `QuadraticQuasiPolynomial.eval`.

See more: motegi-takata-slope-graph-knots p.1
See more: garoufalidis-jones-slopes p.3
Convention: quadratic means of degree at most two, so `a` may vanish, as for the unknot -/
@[ext]
structure QuadraticQuasiPolynomial where
  /-- The coefficient of `n ^ 2`. -/
  a : ℕ → ℚ
  /-- The coefficient of `n`. -/
  b : ℕ → ℚ
  /-- The constant coefficient. -/
  c : ℕ → ℚ
  /-- The three coefficient functions have a common positive period. -/
  exists_period : ∃ π : ℕ, 0 < π ∧
    Function.Periodic a π ∧ Function.Periodic b π ∧ Function.Periodic c π

namespace QuadraticQuasiPolynomial

/-- The value `a(n) n² + b(n) n + c(n)` of a quadratic quasi-polynomial at `n`.

See more: motegi-takata-slope-graph-knots p.1 -/
def eval (P : QuadraticQuasiPolynomial) (n : ℕ) : ℚ :=
  P.a n * (n : ℚ) ^ 2 + P.b n * (n : ℚ) + P.c n

/-- The period of a quadratic quasi-polynomial: the least positive common period of its three
coefficient functions.

See more: garoufalidis-jones-slopes p.4 -/
noncomputable def period (P : QuadraticQuasiPolynomial) : ℕ :=
  sInf {π : ℕ | 0 < π ∧
    Function.Periodic P.a π ∧ Function.Periodic P.b π ∧ Function.Periodic P.c π}

end QuadraticQuasiPolynomial
