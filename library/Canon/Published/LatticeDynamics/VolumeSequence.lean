/-
Sequences of finite volumes for the thermodynamic limit.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Sequences of finite volumes

The dynamics of an infinite lattice system is obtained as a limit: one takes finite volumes that
grow until they exhaust the lattice, and lets each of them evolve under the sum of the interaction
terms that act inside it. For a limit of the spectral flows the volumes have to grow at least
linearly in diameter and at most polynomially in size.

## Main definitions

* `Published.LatticeDynamics.VolumeSequence Γ`: the sequences of finite volumes of the lattice `Γ`.
-/

open scoped NNReal

namespace Published.LatticeDynamics

/-- A **sequence of finite volumes** `Λ` of the lattice `Γ`, for the thermodynamic limit: finite
sets of sites that increase and exhaust the lattice, with a positive rate of growth and with
polynomially many sites. In the conditions on the growth the parameters are real numbers `n ≥ 0`,
which stand for the volumes of their integer parts.

See more: bmns-automorphic-equivalence-within p.24 -/
structure VolumeSequence (Γ : Type*) [PseudoMetricSpace Γ] where
  /-- The finite volumes. -/
  volume : ℕ → Finset Γ
  /-- The volumes increase. -/
  monotone_volume : Monotone volume
  /-- The volumes exhaust the lattice. -/
  exists_mem_volume (x : Γ) : ∃ n, x ∈ volume n
  /-- There are positive numbers `b₁`, `b₂` and `p` with `d(Λ m, (Λ n)ᶜ) ≥ b₁ * (n - m)` and
  `|Λ n| ≤ b₂ * n ^ p`. -/
  exists_growth : ∃ b₁ b₂ p : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < p ∧
    (∀ m n : ℝ≥0, ∀ x ∈ volume ⌊m⌋₊, ∀ y ∉ volume ⌊n⌋₊, b₁ * (n - m) ≤ dist x y) ∧
      ∀ n : ℝ≥0, (volume ⌊n⌋₊).card ≤ b₂ * (n : ℝ) ^ p

end Published.LatticeDynamics
