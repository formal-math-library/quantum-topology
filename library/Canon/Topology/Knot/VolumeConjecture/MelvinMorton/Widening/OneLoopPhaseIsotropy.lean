import Canon.Topology.Knot.VolumeConjecture.MelvinMorton
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OneLoopPhaseWidening

/-- The one-loop phase at inputs that no flat `SU(2)` connection gives: `SF = 0`, `h⁰ = 4`,
`h¹ = 0`, `b₁ = 0`, `dim G = 3`, where the source has `h⁰ = dim H_α ≤ dim G = 3`;
the declaration gives `N_ph = 2·0 + 4 + 0 + (1 + 0)·3 = 7`.
See more: gukov-a-polynomial, Eqs. (6.17)-(6.18).
Catalogue: qt-def-phase-n-ph-in-the-one-loop-chern-simons-formula. -/
theorem oneLoopPhase_isotropy_excess : ChernSimons.oneLoopPhase 0 4 0 0 3 = 7 := by
  norm_num [ChernSimons.oneLoopPhase]

/-- The source's assumption fails at that instance: `h⁰(A^(α))` is the dimension of the part of
the Lie algebra `su(2) ≅ ℝ³` fixed by the adjoint action of the holonomies (the tangent space of
the isotropy group `H_α`, (6.17)); for any family `ρ` of endomorphisms of `ℝ³` the common fixed
subspace `⋂_g ker (ρ g - 1)` never has dimension `4` (it lies in a space of dimension `3`).
See more: gukov-a-polynomial, Eq. (6.17), pdf p. 48.
Catalogue: qt-def-phase-n-ph-in-the-one-loop-chern-simons-formula. -/
theorem finrank_fixed_ne_four (Γ : Type) (ρ : Γ → Module.End ℝ (Fin 3 → ℝ)) :
    Module.finrank ℝ (⨅ g, LinearMap.ker (ρ g - 1) : Submodule ℝ (Fin 3 → ℝ)) ≠ 4 := by
  intro h
  have hle := Submodule.finrank_le (⨅ g, LinearMap.ker (ρ g - 1) : Submodule ℝ (Fin 3 → ℝ))
  rw [h, Module.finrank_fin_fun] at hle
  omega

end OneLoopPhaseWidening
