import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic

/-!
# The Gauss sum of a Brieskorn homology sphere

* `Published3.brieskornGaussSum p N ρ`: the sum that gives the Witten–Reshetikhin–Turaev invariant
  of the Brieskorn homology sphere `Σ(p₀, p₁, p₂)` at the `N`-th root of unity.
-/

namespace Published3

/-- The **Gauss sum of the Brieskorn homology sphere** `Σ(p₀, p₁, p₂)` at the level `N`. With
`P = p₀ p₁ p₂` and `s m = ρ ^ (2m) - ρ ^ (-2m)` it is the sum, over the classes `n` modulo `2PN`
that are no multiples of `N`, of `ρ ^ (-n²) s(n P / p₀) s(n P / p₁) s(n P / p₂) / s(n P)`.

For `ρ = exp (πi / 2PN)` it is the sum in the formula of Lawrence and Rozansky for the
Witten–Reshetikhin–Turaev invariant of the sphere.

See more: hikami-quantum-invariant-brieskorn p.4
Convention: `ρ` is any element of a field, meant to be a primitive root of unity of order `4PN`; the constant in front of the sum is left out. -/
def brieskornGaussSum {K : Type*} [Field K] (p : Fin 3 → ℕ) (N : ℕ) (ρ : K) : K :=
  ∑ n ∈ Finset.range (2 * (∏ j, p j) * N) with ¬ N ∣ n,
    (ρ ^ n ^ 2)⁻¹ *
      (∏ j, (ρ ^ (2 * (n * ((∏ i, p i) / p j))) - (ρ ^ (2 * (n * ((∏ i, p i) / p j))))⁻¹)) /
        (ρ ^ (2 * (n * ∏ i, p i)) - (ρ ^ (2 * (n * ∏ i, p i)))⁻¹)

end Published3
