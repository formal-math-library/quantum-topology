import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Powers of `s = exp(π√-1/N)` and the numbers `[k]` of Akutsu, Deguchi and Ohtsuki

For an integer `N ≥ 2` the representation `F(p)` of Akutsu, Deguchi and Ohtsuki is written with
the number `s = exp(π√-1/N)`, a primitive `2N`-th root of unity, with its powers `s^k` for
complex exponents `k`, and with the numbers `[k] = (s^k - s^{-k})/(s - s^{-1})`. This file holds
these two functions of `k`; the representation is in
`Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki`.

## Main definitions

* `AkutsuDeguchiOhtsuki.sPow N k`: the power `s^k`, read as `exp(kπ√-1/N)`.
* `AkutsuDeguchiOhtsuki.qBracket N k`: the number `[k]`.
-/

namespace AkutsuDeguchiOhtsuki

/-- The power `s^k` of `s = exp(π√-1/N)` with a complex exponent `k`, read as the complex
number `exp(kπ√-1/N)`. It is multiplicative in `k`, it is the `n`-th power of `s` at a natural
number `n`, and `s^N = -1`.

See more: murakami-murakami-colored-jones-volume p.4
See more: murakami-murakami-colored-jones-volume p.3
Convention: `N` is any natural number, where the page has `N ≥ 2`; at `N = 0` the quotient by `N` is `0` and the value is `1`. -/
noncomputable def sPow (N : ℕ) (k : ℂ) : ℂ := Complex.exp (k * Real.pi * Complex.I / N)

/-- The number `[k] = (s^k - s^{-k})/(s - s^{-1})` for `s = exp(π√-1/N)` and a complex number
`k`, the powers of `s` being those of `AkutsuDeguchiOhtsuki.sPow`. For `N ≥ 2` it is
`sin(kπ/N)/sin(π/N)`; so `[0] = 0`, `[1] = 1` and `[N] = 0`.

See more: murakami-murakami-colored-jones-volume p.4
See more: murakami-murakami-colored-jones-volume p.3
Convention: `N` is any natural number, where the page has `N ≥ 2`; at `N = 0` and `N = 1` the denominator `s - s^{-1}` is `0` and the value is `0`. -/
noncomputable def qBracket (N : ℕ) (k : ℂ) : ℂ :=
  (sPow N k - sPow N (-k)) / (sPow N 1 - sPow N (-1))

end AkutsuDeguchiOhtsuki
