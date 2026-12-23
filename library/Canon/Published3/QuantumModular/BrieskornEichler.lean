/-
The values at the points 1/N of the Eichler integrals of a Brieskorn sphere.
-/
import Canon.QuantumModular.PeriodicSign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Eichler integrals of a Brieskorn sphere at the points `1/N`

## Main definitions

* `Published3.brieskornEichlerValue p ℓ N`: the limiting value at `1/N` of the Eichler integral of
  a triple `ℓ`.
-/

open Complex Finset QuantumModular
open scoped Real

namespace Published3

/-- The **limiting value at `1/N` of the Eichler integral** of a triple `ℓ` of the Brieskorn sphere
`Σ(p₀, p₁, p₂)`: with the odd sign `χ` of `ℓ`, of period `2P` for `P = p₀ p₁ p₂`, it is the finite
sum `∑ χ(n) (1 - n/(PN)) exp (πi n²/(2PN))` over `0 ≤ n ≤ PN`. It is the limit of the series
`∑ χ(n) q^(n²/4P)` over `n ≥ 0`, `q = exp (2πiτ)`, as `τ` tends to `1/N` along the vertical
half-line above `1/N`.

See more: hikami-quantum-invariant-brieskorn p.8
Convention: `N` and the `pᵢ` are positive. -/
noncomputable def brieskornEichlerValue (p ℓ : Fin 3 → ℕ) (N : ℕ) : ℂ :=
  ∑ n ∈ range (p 0 * p 1 * p 2 * N + 1), brieskornSign p ℓ n * (1 - n / (p 0 * p 1 * p 2 * N)) *
    cexp (π * I * (n ^ 2 / (2 * (p 0 * p 1 * p 2) * N)))

end Published3
