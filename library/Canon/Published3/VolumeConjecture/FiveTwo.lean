/-
Kashaev's formula for the invariant of the knot 5_2 and its potential function.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core

/-!
# Kashaev's formula for the knot `5₂`

Kashaev's invariant of the knot `5₂` is a double sum over products `(ω)_k = (1 - ω) ⋯ (1 - ω ^ k)`
at a root of unity `ω`. For large orders it is governed by the stationary points of a potential
function of two variables, built from dilogarithms.

## Main definitions

* `Published3.fiveTwoSum ω N`: the double sum.
* `Published3.fiveTwoPotential z u`: the potential function.
-/

noncomputable section

namespace Published3

open Complex ComplexConjugate

/-- **Kashaev's invariant of the knot `5₂`** at an `N`-th root of unity `ω`: the sum of the numbers
`(ω)_l ^ 2 / (ω)_k^* · ω ^ (-k (l + 1))` over `0 ≤ k ≤ l < N`, where `(ω)_k` is the product
`(1 - ω) (1 - ω ^ 2) ⋯ (1 - ω ^ k)` and the star is complex conjugation.

See more: kashaev-hyperbolic-volume-conjecture p.3
See more: standard textbooks
Convention: the source takes `ω = exp (2πi / N)`; here `ω` is any complex number. -/
def fiveTwoSum (ω : ℂ) (N : ℕ) : ℂ :=
  ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (l + 1),
    qPochhammerSelf ω l ^ 2 / conj (qPochhammerSelf ω k) * (ω ^ (k * (l + 1)))⁻¹

/-- The **potential function of the knot `5₂`**: `2 Li₂(z) + Li₂(1/u) + log z log u - π² / 2`. In
the limit of large `N` the double sum for the knot is approximated by the double integral of
`exp (i N / (2π) · V(z, u))` with this function `V`.

See more: kashaev-hyperbolic-volume-conjecture p.5
See more: kashaev-hyperbolic-volume-conjecture p.6
Convention: the dilogarithm and the logarithms are the principal ones. -/
def fiveTwoPotential (z u : ℂ) : ℂ :=
  2 * dilog z + dilog (1 / u) + log z * log u - Real.pi ^ 2 / 2

end Published3

end
