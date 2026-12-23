/-
Seiberg-Witten monopoles on an open subset of a three-manifold.
-/
import Canon.SeibergWitten.Monopole

/-!
# Monopoles on an open set

The Seiberg-Witten equations are local, so that one can speak of their solutions on an open subset
of a three-manifold, for instance on a neck or a cylindrical end, or on a part of `ℝ³`.  The
manifold carries a frame `e`, which is orthonormal for its metric, and a vector field `u` without
zeros, which gives the spin-c structure, as in `Canon.SeibergWitten.Monopole`.

## Main definition

* `Published3.SeibergWitten.IsMonopoleOn he u η U c`: the configuration `c` is smooth on `U` and
  solves the equations perturbed by `i η` there.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace Published3.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The configuration `c = (ψ, A₀ + i a)` is a smooth *monopole on the open set* `U` for the
perturbation `i η`: it is smooth on `U` and solves the perturbed Seiberg-Witten equations
`D_A ψ = 0` and `∗(F_A + i η) = (1/2) q(ψ)` at every point of `U`.

See more: bohn-intro-sw-3-manifolds p.66
Convention: frame model as for `SeibergWitten.IsMonopole`, with classical derivatives; the source has `U = M`, for a closed `M`. `U` is meant to be open; for other sets the derivatives are those of `c` on all of `M`. -/
def IsMonopoleOn (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (U : Set M)
    (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) : Prop :=
  ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ c U ∧
    ∀ x ∈ U, _root_.SeibergWitten.seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0

end Published3.SeibergWitten
