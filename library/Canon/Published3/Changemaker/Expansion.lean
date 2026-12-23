/-
Expansions of standard bases of changemaker lattices.
-/
import Canon.Published3.Changemaker.StandardBasis
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Expansions of standard bases

The standard bases of the changemaker lattices that are linear lattices, or sums of them, are built
from a few small ones by adding one vector at a time.

## Main definitions

* `Published3.Changemaker.runVector k j`: the vector `-eⱼ + eⱼ₋₁ + ⋯ + e_k`.
* `Published3.Changemaker.IsExpansionAt σ m`: the vectors `v₁, …, v_m` of the standard basis are an
  expansion of `v₁, …, v_{m-1}`.
-/

namespace Published3.Changemaker

open Matrix

variable {n : ℕ}

/-- The integer vector `-eⱼ + eⱼ₋₁ + ⋯ + e_k`. -/
def runVector (k j : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  -Pi.single j 1 + ∑ i ∈ Finset.Ico k j, Pi.single i 1

/-- Let `v₁, …, vₙ` be the standard basis for the changemaker `σ`, and `|v| = ⟨v, v⟩`.  The vectors
`S_m = {v₁, …, v_m}` are an **expansion** of `S_{m-1}` if there is an index `k < m` such that
`v_m = -e_m + e_{m-1} + ⋯ + e_k`, the norm `|vᵢ|` is `2` for `k + 1 < i < m`, and `|v_{k+1}| ≥ 3` in
case `k + 1 < m` and `k ≠ 0`.

See more: greene-lens-space-realization p.26
Convention: the condition `|v_{k+1}| ≥ 3` is not imposed for `k = 0`; the source states it without this exception, but uses the exception when it builds bases from the empty one (p. 46 and p. 55), where the first vector `-e_m + e_{m-1} + ⋯ + e_0` comes after vectors of norm `2`. -/
def IsExpansionAt (σ : Fin (n + 1) → ℤ) (m : Fin (n + 1)) : Prop :=
  ∃ k < m, standardVector σ m = runVector k m ∧
    (∀ i < m, (k : ℕ) + 1 < i → standardVector σ i ⬝ᵥ standardVector σ i = 2) ∧
    (k ≠ 0 → ∀ i < m, (i : ℕ) = k + 1 → 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i)
deriving Decidable

end Published3.Changemaker
