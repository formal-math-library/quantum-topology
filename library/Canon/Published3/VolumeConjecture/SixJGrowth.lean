/-
The growth rate of the quantum 6j-symbols in terms of the Lobachevsky function.
-/
import Canon.Hyperbolic.Lobachevsky

/-!
# The growth rate of the quantum 6j-symbols

The logarithm of a quantum `6j`-symbol at a root of unity of order `r` grows at most like `r`. The
largest possible growth rate is a function of the six angles `2π n / r` that belong to the colours
`n` of the edges of a tetrahedron. It is built from values of the Lobachevsky function: those for
the quantum factorials in the largest summand of the symbol and those for the four triangles.

## Main definitions

* `Published3.sixJPhase θ Z`: the part of the growth rate that belongs to a summand.
* `Published3.trianglePhase α β γ`: the part that belongs to a triangle.
* `Published3.sixJGrowth θ`: the growth rate.
-/

noncomputable section

namespace Published3

open Hyperbolic

/-- The half sums `U₁, …, U₄` of the angles over the four triangles. -/
def triangleHalfSum (θ : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![(θ 0 + θ 1 + θ 2) / 2, (θ 0 + θ 4 + θ 5) / 2, (θ 1 + θ 3 + θ 5) / 2, (θ 2 + θ 3 + θ 4) / 2]

/-- The half sums `V₁, V₂, V₃` of the angles over the three quadrilaterals. -/
def quadrilateralHalfSum (θ : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(θ 0 + θ 1 + θ 3 + θ 4) / 2, (θ 0 + θ 2 + θ 3 + θ 5) / 2, (θ 1 + θ 2 + θ 4 + θ 5) / 2]

/-- The growth rate of a summand of the quantum `6j`-symbol: the function
`F(Z, θ₁, …, θ₆) = Λ(Z - U₁) + ⋯ + Λ(Z - U₄) + Λ(V₁ - Z) + Λ(V₂ - Z) + Λ(V₃ - Z) - Λ(Z)`, where `Λ`
is the Lobachevsky function and `Uᵢ` and `Vⱼ` are the half sums of the angles `θ₁, …, θ₆` over the
triangles `123`, `156`, `246`, `345` and the quadrilaterals `1245`, `1346`, `2356`.

See more: bdky-growth-quantum-6j p.7
Convention: the angles are numbered from zero. -/
def sixJPhase (θ : Fin 6 → ℝ) (Z : ℝ) : ℝ :=
  ∑ i, lobachevsky (Z - triangleHalfSum θ i) + ∑ j, lobachevsky (quadrilateralHalfSum θ j - Z) -
    lobachevsky Z

/-- The growth rate of the factor of the quantum `6j`-symbol that belongs to a triangle with the
angles `α`, `β` and `γ`: half of `Λ((α + β + γ) / 2)` minus `Λ((α + β - γ) / 2)`,
`Λ((α - β + γ) / 2)` and `Λ((-α + β + γ) / 2)`.

See more: bdky-growth-quantum-6j p.7 -/
def trianglePhase (α β γ : ℝ) : ℝ :=
  1 / 2 * (lobachevsky ((α + β + γ) / 2) - lobachevsky ((α + β - γ) / 2) -
    lobachevsky ((α - β + γ) / 2) - lobachevsky ((-α + β + γ) / 2))

/-- **The growth rate of the quantum `6j`-symbols**, which their logarithms do not exceed: the
function `V(θ₁, …, θ₆)` of the six angles `θ = 2π n / r`, which is the maximum of
`F(Z, θ₁, …, θ₆)` over the `Z` with `max Uᵢ ≤ Z ≤ min (Vⱼ, 2π)` plus the terms of the four
triangles `123`, `156`, `246` and `345`.

See more: bdky-growth-quantum-6j p.7
Convention: the angles are numbered from zero; the maximum exists for the angles of admissible colours, and the supremum is taken for all angles. -/
def sixJGrowth (θ : Fin 6 → ℝ) : ℝ :=
  sSup (sixJPhase θ '' {Z | (∀ i, triangleHalfSum θ i ≤ Z) ∧ (∀ j, Z ≤ quadrilateralHalfSum θ j) ∧
      Z ≤ 2 * Real.pi}) +
    trianglePhase (θ 0) (θ 1) (θ 2) + trianglePhase (θ 0) (θ 4) (θ 5) +
    trianglePhase (θ 1) (θ 3) (θ 5) + trianglePhase (θ 2) (θ 3) (θ 4)

end Published3

end
