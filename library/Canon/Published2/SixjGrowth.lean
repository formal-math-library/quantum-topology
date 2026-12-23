/-
The growth rate of the terms of a coloured Jones polynomial.
-/
import Canon.Hyperbolic.Lobachevsky

/-!
# The growth rate of the terms for the Borromean rings

At the root of unity `q = exp(2πi/r)`, `r` odd, the absolute value of the quantum factorial `{n}!`
is `exp(-r/(2π) Λ(2πn/r))` up to a power of `r`, where `Λ` is the Lobachevsky function. So the
terms of Habiro's sum for the Borromean rings grow exponentially, at the rate defined here.

## Main definition

* `Published2.SixjGrowth.borromeanRate α θ`: the function `f(α, θ)` of the Borromean rings.
-/

open Hyperbolic

noncomputable section

namespace Published2.SixjGrowth

/-- The function `f(α, θ) = Λ(α + θ) - Λ(α - θ) + 2/3 Λ(θ) - 2/3 Λ(2θ)`. In Habiro's formula for
the coloured Jones polynomial of the Borromean rings, coloured by `k`, `l` and `n`, at
`t = exp(4πi/r)` the logarithm of the absolute value of the term with index `j` is
`-r/(2π) (f(α, θ) + f(β, θ) + f(γ, θ))`, up to a multiple of `log r`, where `α`, `β`, `γ` and `θ`
are `2π/r` times `k`, `l`, `n` and `j`.

See more: detcherry-kalfagianni-yang-tv-volume p.17 -/
def borromeanRate (α θ : ℝ) : ℝ :=
  lobachevsky (α + θ) - lobachevsky (α - θ) + 2 / 3 * lobachevsky θ - 2 / 3 * lobachevsky (2 * θ)

end Published2.SixjGrowth
