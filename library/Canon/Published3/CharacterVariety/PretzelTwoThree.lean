/-
The equations of the `SL₂(ℂ)`-character variety of the `(-2, 3, 2n + 1)`-pretzel knots.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The character variety of the `(-2, 3, 2n + 1)`-pretzel knot

The group of the `(-2, 3, 2n + 1)`-pretzel knot is `⟨a, w | w ^ n E = F w ^ n⟩` with
`E = a w a⁻¹ w⁻¹ a⁻¹` and `F = a⁻¹ w⁻¹ a w a w⁻¹`, where `a` is a meridian.  The character of a
representation in `SL₂(ℂ)` is determined by the traces `x`, `y`, `z` of `a`, `w` and `a w`, and
these satisfy two equations `P = 0` and `Q_n = 0`, which come from the traces of `E` and `F` and of
`w ^ n E a` and `F w ^ n a`.  The resultant of `P` and `Q_n` with respect to `z` is an equation in
`x` and `y` alone.

## Main definitions

* `Published3.PretzelTwoThree.relationIdeal n`: the ideal `(P, Q_n)` of `ℂ[x, y, z]`.
* `Published3.PretzelTwoThree.traceResultant n`: the resultant of `P` and `Q_n` with respect to `z`.
-/

noncomputable section

namespace Published3.PretzelTwoThree

open MvPolynomial

/-- The Chebyshev polynomial `S_k` at the variable `y`: `S_0 = 1`, `S_1 = y` and
`S_{k+1} = y S_k - S_{k-1}` for all integers `k`. -/
def chebyshevY (k : ℤ) : MvPolynomial (Fin 3) ℂ :=
  Polynomial.aeval (X 1) (Polynomial.Chebyshev.S ℂ k)

/-- The polynomial `P`, the difference of the traces of `E` and `F`. -/
def traceP : MvPolynomial (Fin 3) ℂ :=
  X 0 - X 0 * X 1 + (-3 + X 0 ^ 2 + X 1 ^ 2) * X 2 - X 0 * X 1 * X 2 ^ 2 + X 2 ^ 3

/-- The polynomial `Q_n`, the difference of the traces of `w ^ n E a` and `F w ^ n a`. -/
def traceQ (n : ℤ) : MvPolynomial (Fin 3) ℂ :=
  chebyshevY (n - 2) + chebyshevY (n - 3) - chebyshevY (n - 4) - chebyshevY (n - 5) -
      chebyshevY (n - 2) * X 0 ^ 2 +
    (chebyshevY (n - 1) + chebyshevY (n - 3) + chebyshevY (n - 4)) * X 0 * X 2 -
      (chebyshevY (n - 2) + chebyshevY (n - 3)) * X 2 ^ 2

/-- The **ideal of the character variety** of the `(-2, 3, 2n + 1)`-pretzel knot: the ideal
`(P, Q_n)` of `ℂ[x, y, z]`, where `x`, `y`, `z` stand for the traces of `a`, `w` and `a w`.

See more: le-tran-aj-conjecture p.17
See more: le-tran-aj-conjecture p.20
Convention: the variables `x`, `y`, `z` are `X 0`, `X 1`, `X 2`; `n` is any integer; the polynomials `S_k` are Mathlib's `Polynomial.Chebyshev.S`. -/
def relationIdeal (n : ℤ) : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {traceP, traceQ n}

/-- A polynomial in `x`, `y` and `z` as a polynomial in `z`, whose coefficients are polynomials in
`x` and `y`. -/
def inZ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ) :=
  aeval ![Polynomial.C (X 0), Polynomial.C (X 1), Polynomial.X]

/-- The **resultant** of the two equations `P` and `Q_n` with respect to `z`: a polynomial in the
traces `x` and `y`, which vanishes where `P` and `Q_n` have a common zero `z`.

See more: le-tran-aj-conjecture p.22
Convention: the variables `x`, `y` of the resultant are `X 0`, `X 1`. -/
def traceResultant (n : ℤ) : MvPolynomial (Fin 2) ℂ :=
  (inZ traceP).resultant (inZ (traceQ n))

end Published3.PretzelTwoThree

end
