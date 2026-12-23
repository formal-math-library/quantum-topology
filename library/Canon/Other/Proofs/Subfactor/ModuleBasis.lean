import Canon.Other.Proofs.Subfactor.L2

/-!
# The dimension of a module over a finite von Neumann algebra

Let `N` be a finite von Neumann algebra acting on a Hilbert space `H`. An isometry of `H` into a
multiple of `L²(N)` which commutes with `N` is the same as a family of intertwiners
`L i : L²(N) → H` with `∑ L i (L i)⋆ = 1`. The coupling constant of `H` is the trace of the range
projection of the isometry, `∑ ‖L i 1̂‖²`.

## Main definitions

* `Canon.FiniteVonNeumannAlgebra.IsModuleBasis π L`: an intertwining isometry into copies of
  `L²(N)`.
* `Canon.FiniteVonNeumannAlgebra.moduleDim π`: the coupling constant.
-/

open ContinuousLinearMap
open scoped ENNReal InnerProductSpace

universe u v w

namespace Canon.FiniteVonNeumannAlgebra

variable {N : Type u} [CStarAlgebra N] [FiniteVonNeumannAlgebra N]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of operators `L i : L²(N) → H` intertwining the actions of `N` with
`∑ L i (L i)⋆ = 1` pointwise; equivalently, an intertwining isometry `η ↦ ((L i)⋆ η)` of `H` into a
multiple of `L²(N)`.
-/
def IsModuleBasis (π : N →⋆ₐ[ℂ] (H →L[ℂ] H)) {ι : Type w} (L : ι → L2 N →L[ℂ] H) : Prop :=
  (∀ i a, L i ∘L leftMul a = π a ∘L L i) ∧ ∀ η, HasSum (fun i => L i (adjoint (L i) η)) η

/-- The coupling constant `dim_N H`: the sum of the `‖L i 1̂‖²` for a family as in
`IsModuleBasis`, which is the trace of the range projection of the isometry. All such families
give the same value.

-/
noncomputable def moduleDim (π : N →⋆ₐ[ℂ] (H →L[ℂ] H)) : ℝ≥0∞ :=
  ⨅ (s : Set (ℕ × (L2 N →L[ℂ] H))) (_ : IsModuleBasis π fun p : s => p.1.2),
    ∑' p : s, ENNReal.ofReal (‖p.1.2 (toL2 1)‖ ^ 2)

end Canon.FiniteVonNeumannAlgebra
