/-
The Euler characteristic of a two-dimensional orbifold with cone points.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs

/-!
# The orbifold Euler characteristic

The Euler characteristic of a compact surface with cone points decides which geometry the orbifold
has.  Among the orbifolds with boundary only few are not hyperbolic; the Seifert fibre spaces over
these are the solid torus, the thickened torus and the twisted interval bundle over the Klein
bottle.

## Main definitions

* `Published3.Seifert.orbifoldEulerChar`: the Euler characteristic.
* `Published3.Seifert.IsHyperbolicOrbifold`: it is negative.
-/

namespace Published3.Seifert

/-- The **orbifold Euler characteristic** of the compact surface `Σ` of genus `g` with `n` holes and
with cone points of the orders `α₁, …, α_r`: the number `χ(Σ) + (1/α₁ - 1) + ⋯ + (1/α_r - 1)`.  Here
`χ(Σ)` is `2 - 2g - n` for an orientable surface and `2 - g - n` otherwise.

See more: bmw-thurston-s-theorem p.34
Convention: the order `0` stands for `∞`, with `1/∞ = 0`; holes are written as such, not as punctures. -/
def orbifoldEulerChar (orientable : Bool) (g n : ℕ) {r : ℕ} (α : Fin r → ℕ) : ℚ :=
  2 - (if orientable then 2 * g else g) - n + ∑ i, ((α i : ℚ)⁻¹ - 1)

/-- The compact surface of genus `g` with `n` holes and with cone points of the orders `α₁, …, α_r`
is a **hyperbolic orbifold**: its Euler characteristic is negative.

See more: bmw-thurston-s-theorem p.34 -/
def IsHyperbolicOrbifold (orientable : Bool) (g n : ℕ) {r : ℕ} (α : Fin r → ℕ) : Prop :=
  orbifoldEulerChar orientable g n α < 0

end Published3.Seifert
