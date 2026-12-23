/-
Quantum modularity of a function on the rational numbers.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Quantum modularity

The Kashaev invariants of a hyperbolic knot at all roots of unity make a function `J` of a rational
number `x`.  Zagier conjectured that `J (γ x) / J x`, for a matrix `γ` in `SL(2, ℤ)`, has an
asymptotic expansion as `x` tends to infinity with bounded denominator, which is exponential with
the complex volume of the knot as its rate.

## Main definitions

* `Published3.IsQuantumModular J V C D`: the function `J` on the rational numbers has such
  expansions, with the exponential rate given by the complex number `V`, the constants `C` and the
  coefficients `D`.
-/

open scoped Real MatrixGroups

open Filter

namespace Published3

/-- The small parameter `ħ = 2 π i / (x - γ⁻¹ ∞)` of the expansion at the matrix `γ = (a b; c d)`,
for which `γ⁻¹ ∞ = -d / c`. -/
noncomputable def modularityParameter (γ : SL(2, ℤ)) (x : ℚ) : ℂ :=
  2 * π * Complex.I / (x + (γ 1 1 : ℂ) / γ 1 0)

/-- The leading part `(2 π / ħ) ^ (3 / 2) * exp (V / ħ)` of the expansions. -/
noncomputable def modularityFactor (V ħ : ℂ) : ℂ :=
  (2 * π / ħ) ^ (3 / 2 : ℂ) * Complex.exp (V / ħ)

/-- **Quantum modularity** of a function `J` on the rational numbers: the relation of Zagier's
modularity conjecture, with an exponential rate `V`, constants `C α` and coefficients `D α n`.  For
every matrix `γ = (a b; c d)` in `SL(2, ℤ)` with `γ ∞ = a / c = α` and every `M`,

`J (γ x) / J x = (2 π / ħ) ^ (3 / 2) exp (V / ħ) C α (∑_{n < M} D α n ħ ^ n + O(ħ ^ M))`,
`ħ = 2 π i / (x - γ⁻¹ ∞)`,

as `x` tends to infinity through rational numbers of bounded denominator.  The implied constant
depends on `α`, on `M` and on the bound for the denominators only.

See more: bettin-drappeau-modularity-value-distribution p.3
Convention: the relation of the conjecture for any function `J` and any number `V` in place of `i (Vol - i cs)`; the coefficients may be any complex numbers. -/
def IsQuantumModular (J : ℚ → ℂ) (V : ℂ) (C : ℚ → ℂ) (D : ℚ → ℕ → ℂ) : Prop :=
  ∀ (α : ℚ) (M N : ℕ), ∃ K : ℝ, ∀ γ : SL(2, ℤ), γ 1 0 ≠ 0 → (γ 0 0 : ℚ) / γ 1 0 = α →
    ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ N}, ∃ e : ℂ,
      ‖e‖ ≤ K * ‖modularityParameter γ x‖ ^ M ∧
        J ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1)) / J x =
          modularityFactor V (modularityParameter γ x) * C α *
            (∑ n ∈ Finset.range M, D α n * modularityParameter γ x ^ n + e)

end Published3
