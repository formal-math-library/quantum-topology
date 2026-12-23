/-
Quantum 6j-symbols seen as functions of the parameter, and their absolute values at roots of unity.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Canon.QuantumGroup.CurlyFactorial
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

/-!
# The size of quantum 6j-symbols at roots of unity

Two measures of the size of a quantum `6j`-symbol at a root of unity.

* Costantino's: the symbol is a function of `t = q^{1/2}` whose square is rational in `t`, and
  one takes the square root of the absolute value of the lowest Laurent coefficient of the square
  as a function of `q` at `q = e^{2πi/n}`, where `q^{1/2}` is near `e^{πi/n}`.
* The one of Belletti, Detcherry, Kalfagianni and Yang: for odd `r` and colours up to `r - 2` the
  defining formula has a value at `q = e^{2πi/r}`, written with `{m} = q^m - q^{-m}`.

## Main definitions

* `QuantumGroup.IsAdmissibleSpinTuple`: admissible 6-tuples of half-integers, with no level.
* `QuantumGroup.racahFunction`: the `6j`-symbol of `b` as a function of `t = q^{1/2}`.
* `QuantumGroup.sqrtNearRoot`: the branch of `q^{1/2}` near `q = e^{2πi/n}`.
* `QuantumGroup.sixJLeadingAbs`: the number `|ev_n|` of the `6j`-symbol of `b`.
* `QuantumGroup.sixJMagnitude`: the absolute value `J_r` at `q = e^{2πi/r}`.
-/

noncomputable section

open Real

namespace QuantumGroup

/-- An admissible 6-tuple of half-integers, with no level: each of the four triples
`(b₀, b₁, b₂)`, `(b₀, b₄, b₅)`, `(b₃, b₁, b₅)`, `(b₃, b₄, b₂)` is an admissible triple, that is,
consists of non-negative half-integers with integral sum that satisfy the triangle inequalities.

See more: costantino-6j-hyperbolic-volume p.7 -/
def IsAdmissibleSpinTuple (b : Fin 6 → ℚ) : Prop :=
  IsAdmissibleSpinTriple (b 0) (b 1) (b 2) ∧ IsAdmissibleSpinTriple (b 0) (b 4) (b 5) ∧
    IsAdmissibleSpinTriple (b 3) (b 1) (b 5) ∧ IsAdmissibleSpinTriple (b 3) (b 4) (b 2)

/-- The quantum `6j`-symbol `|b₀ b₁ b₂; b₃ b₄ b₅|` of a 6-tuple of half-integers as a function of
the variable `t = q^{1/2}`: the product of the four triangle coefficients `Δ`, the sign
`(√-1)^(-2∑bᵢ)` and the alternating sum of Racah in the quantum factorials at `t`, that is
`QuantumGroup.spinSixJSymbol` at the parameter `t`.  It is `0` if `b` is not admissible, and at the
finitely many `t` where a factorial in a denominator of the formula vanishes: no Laurent series
depends on its value there.  Its square is a rational function of `t`, and the tests show that every
meromorphic square root of the square has the same `|ev_n|`.

See more: costantino-6j-hyperbolic-volume p.7
See more: costantino-6j-hyperbolic-volume p.14
Convention: the page leaves the branches of the square roots in `Δ` open: they are principal at each point, so a branch differs from this function by a sign at each point and only the square enters `|ev_n|`; a default `0` where the formula has no value: `t = 0`, `b` inadmissible, a vanishing denominator. -/
def racahFunction (b : Fin 6 → ℚ) (t : ℂ) : ℂ :=
  open Classical in
  if h : t ≠ 0 ∧ IsAdmissibleSpinTuple b then
    let v := Units.mk0 t h.1
    triangleCoefficient v (b 0) (b 1) (b 2) * triangleCoefficient v (b 0) (b 4) (b 5) *
      triangleCoefficient v (b 3) (b 1) (b 5) * triangleCoefficient v (b 3) (b 4) (b 2) *
        (Complex.I ^ (-⌊2 * (b 0 + b 1 + b 2 + b 3 + b 4 + b 5)⌋) *
          racahSum (qFactorial v) ⌊2 * b 0⌋₊ ⌊2 * b 1⌋₊ ⌊2 * b 2⌋₊ ⌊2 * b 3⌋₊ ⌊2 * b 4⌋₊ ⌊2 * b 5⌋₊)
  else 0

/-- The branch of `q^{1/2}` near `q_n = e^{2πi/n}` that takes the value `e^{πi/n}` at `q_n`. -/
def sqrtNearRoot (n : ℕ) (q : ℂ) : ℂ :=
  Complex.exp (π * Complex.I / n) * (q / Complex.exp (2 * π * Complex.I / n)) ^ (1 / 2 : ℂ)

/-- The absolute value `|ev_n|` of the evaluation at `q_n = e^{2πi/n}` of the quantum `6j`-symbol
of `b`, the evaluation of a meromorphic function being the coefficient of the lowest term of its
Laurent series in `q` at `q_n`.  The symbol has square roots and its square is rational in
`q^{1/2}`; the evaluation being multiplicative, `|ev_n|` of the symbol is the square root of that of
the square.  The tests show that it is `|c_n(S)| ∏_T |c_n(Δ(T)²)|^{1/2}` for the sum `S` and the
four `Δ`, with `c_n` the lowest coefficient in `q - q_n`.

See more: costantino-6j-hyperbolic-volume p.2
See more: costantino-6j-hyperbolic-volume p.3
See more: costantino-6j-hyperbolic-volume p.7
Convention: only `|ev_n|` is defined, all the theorem uses: branches of the square roots change the phase alone; `q^{1/2}` is the branch with the value `e^{πi/n}` at `q_n`; the lowest coefficient of a function vanishing near the point is `0`; meant for admissible `b` and `n ≥ 2`. -/
def sixJLeadingAbs (n : ℕ) (b : Fin 6 → ℚ) : ℝ :=
  √‖meromorphicTrailingCoeffAt (fun q => racahFunction b (sqrtNearRoot n q) ^ 2)
    (Complex.exp (2 * π * Complex.I / n))‖

/-- The absolute value `|Δ(a, b, c)|` of the triangle coefficient at `q = e^{2πi/r}` in the
factorials `{m}!`, for colours with even sum: the square root of
`|{x}! {y}! {w}!| / |{s + 1}!|`, where `x`, `y`, `w` are the halved triangle excesses and `s` is
the halved sum. -/
def triangleMagnitude (r a b c : ℕ) : ℝ :=
  √(‖curlyFactorial r ((a + b - c) / 2) * curlyFactorial r ((b + c - a) / 2) *
      curlyFactorial r ((a + c - b) / 2)‖ / ‖curlyFactorial r ((a + b + c) / 2 + 1)‖)

/-- The absolute value of the quantum `6j`-symbol at `q = e^{2πi/r}`: `ζ_r = 2 sin (2π/r)` times
`J_r`, the product of the four `|Δ|` times the absolute value of the alternating sum in the
factorials `{m}! = {1} {2} ⋯ {m}`, `{i} = q^i - q^{-i}`; the tests show that it is
`‖turaevViroSixJSymbol‖`.

See more: bdky-growth-quantum-6j p.5
See more: bdky-growth-quantum-6j p.4
Convention: `ζ_r⁻¹` and the four `ζ_r^{1/2}` of the `Δ`s are collected to one factor `ζ_r`, and units have modulus one; colours are `a 0, …, a 5` for the page's `n₁, …, n₆`; meant for `r`-admissible 6-tuples and odd `r ≥ 3`. -/
def sixJMagnitude (r : ℕ) (a : Fin 6 → ℕ) : ℝ :=
  turaevViroZeta r *
    (triangleMagnitude r (a 0) (a 1) (a 2) * triangleMagnitude r (a 0) (a 4) (a 5) *
      triangleMagnitude r (a 1) (a 3) (a 5) * triangleMagnitude r (a 2) (a 3) (a 4) *
        ‖racahSum (curlyFactorial r) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)‖)

end QuantumGroup
