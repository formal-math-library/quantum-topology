import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Asymptotic expansions of level sequences

A sequence indexed by the level, such as that of the quantum invariants of a three-manifold, is
expanded as a finite sum of oscillating phases times power series in the inverse square root of
the level, with an error bound that is uniform over the phases.
-/

noncomputable section

open Filter Asymptotics

namespace Canon

/-- The partial sum, up to the order `L`, of the expansion with phases `c`, growth exponents `d`
and coefficients `b`, evaluated at the level `k`:
`∑ⱼ exp (2πi k cⱼ) k ^ dⱼ ∑_{l ≤ L} b j l k ^ (-l / 2)`. -/
def expansionPartialSum {m : ℕ} (c : Fin m → UnitAddCircle) (d : Fin m → ℝ) (b : Fin m → ℕ → ℂ)
    (L k : ℕ) : ℂ :=
  ∑ j, (AddCircle.toCircle (k • c j) : ℂ) * ((((k : ℝ) ^ d j : ℝ)) : ℂ) *
    ∑ l ∈ Finset.range (L + 1), b j l * ((((k : ℝ) ^ (-(l : ℝ) / 2) : ℝ)) : ℂ)

/-- A sequence `Z` indexed by the level `k` has, in the sense of Poincaré, the asymptotic
expansion with phases `c`, growth exponents `d` and coefficients `b`, with uniform error bound: for
every order `L` it differs from the partial sum of order `L` by `O(k ^ (d₀ - (L + 1) / 2))`, where
`d₀` is the largest of the exponents.


-/
def HasUniformExpansion (Z : ℕ → ℂ) {m : ℕ} (c : Fin (m + 1) → UnitAddCircle)
    (d : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℕ → ℂ) : Prop :=
  ∀ L : ℕ, (fun k : ℕ ↦ Z k - expansionPartialSum c d b L k) =O[atTop]
    fun k : ℕ ↦ (k : ℝ) ^ (Finset.univ.sup' Finset.univ_nonempty d - ((L : ℝ) + 1) / 2)

end Canon

end
