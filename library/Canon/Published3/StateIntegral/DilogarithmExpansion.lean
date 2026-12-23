/-
The asymptotic expansion of Faddeev's quantum dilogarithm.
-/
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# The asymptotic expansion of the quantum dilogarithm

When `b` tends to `0`, the logarithm of Faddeev's quantum dilogarithm `Φ_b(x / 2πb)` has an
asymptotic expansion in the odd powers of `2πi b²`, from the power `-1` on.  Its first coefficient
is the classical dilogarithm `Li₂(-exp x)`, and the others are multiples of the derivatives of even
order of this function.

## Main definitions

* `Published3.quantumDilogarithmCoeff n x`: the coefficient of `(2πi b²) ^ (2n - 1)`.
-/

noncomputable section

open Complex

namespace Published3

/-- The coefficient of `(2πi b²) ^ (2n - 1)` in the asymptotic expansion of `log Φ_b(x / 2πb)` for
`b → 0`, where `Φ_b` is Faddeev's quantum dilogarithm: the value `B_{2n}(1/2)` of the Bernoulli
polynomial, over `(2n)!`, times the derivative of order `2n` of `Li₂(-exp x)` with respect to `x`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.31
See more: andersen-kashaev-new-formulation-teichmuller p.10
Convention: `x` lies in the strip `|Im x| < π`, where the principal dilogarithm `Li₂(-exp x)` is holomorphic; elsewhere the formula is a default. -/
def quantumDilogarithmCoeff (n : ℕ) (x : ℂ) : ℂ :=
  (((Polynomial.bernoulli (2 * n)).eval (1 / 2) / (2 * n).factorial : ℚ) : ℂ) *
    iteratedDeriv (2 * n) (fun y => dilog (-exp y)) x

end Published3
