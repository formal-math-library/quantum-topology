/-
The ground state vector of a Hamiltonian with a spectral gap.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Gapped ground states

A quantum system is gapped when the lowest energy level of its Hamiltonian is simple and the other
levels stay away from it.  The vector state of the lowest level is then determined up to a phase.

## Main definition

* `Published.Quantum.IsGappedGroundVector H Ψ Δ`: the unit vector `Ψ` is the ground state of the
  Hamiltonian `H`, with a spectral gap `Δ` above it.
-/

namespace Published.Quantum

/-- The unit vector `Ψ` is the ground state of the Hamiltonian `H`, and `H` has a spectral gap
`Δ > 0` above it: `H` is a bounded self-adjoint operator on a complex Hilbert space, the
eigenvectors for some energy `E₀` are the multiples of `Ψ`, so that the ground state is unique up to
a phase, and the spectrum of `H` lies in `{E₀} ∪ [E₀ + Δ, ∞)`.

See more: hastings-michalakis-quantization-hall-conductance p.2, hastings-michalakis-quantization-hall-conductance p.8

Convention: the source has a finite-dimensional system; "has a spectral gap `Δ`" is used as on p.8, so that `Δ` may be any positive lower bound of the distance to the first excited level. -/
structure IsGappedGroundVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (Ψ : E) (Δ : ℝ) : Prop where
  /-- The Hamiltonian is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint H
  /-- The ground state is normalised. -/
  norm_eq_one : ‖Ψ‖ = 1
  /-- The gap is positive. -/
  pos : 0 < Δ
  /-- The energy of `Ψ` is a simple eigenvalue, and the rest of the spectrum is at least `Δ`
  above it. -/
  exists_energy : ∃ E₀ : ℝ, Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ) = ℂ ∙ Ψ ∧
    spectrum ℝ H ⊆ {E₀} ∪ Set.Ici (E₀ + Δ)

end Published.Quantum
