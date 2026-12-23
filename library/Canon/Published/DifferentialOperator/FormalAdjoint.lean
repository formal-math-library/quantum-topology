/-
The formal adjoint of a differential operator in local coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The formal adjoint of a differential operator in local coordinates

In local coordinates a linear differential operator between two Hermitian bundles is
`P u = ∑ i, a i (∂^{v i} u)`, with functions `a i` that take values in linear maps, and the volume
measure has a density `ρ`. The formal adjoint `Pᵗ`, for which `∫ ⟪P u, w⟫ ρ = ∫ ⟪u, Pᵗ w⟫ ρ`, is
found by integration by parts.

* `Published.DifferentialOperator.formalAdjoint ρ v a`: the formal adjoint.
-/

namespace Published.DifferentialOperator

open scoped InnerProduct

/-- The formal adjoint `Pᵗ` of the differential operator `P u = ∑ i, a i (∂^{v i} u)`, with respect
to the measure of density `ρ`: it is `Pᵗ w = ρ⁻¹ ∑ i, (-1) ^ |v i| ∂^{v i} (ρ (a i)† w)`. Here
`∂^{v i}` is the iterated derivative in the directions of the vectors of the list `v i`, which is a
partial derivative if these are coordinate vectors, `|v i|` is its order, and `†` is the adjoint of
a linear map.

See more: bohn-intro-sw-3-manifolds p.121
Convention: the operator is given in local coordinates and orthonormal frames, with smooth coefficients, and the volume measure by its density ρ, which has no zero. -/
noncomputable def formalAdjoint {𝕜 E F G ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (ρ : E → ℝ) (v : ι → List E) (a : ι → E → F →L[𝕜] G) (w : E → G) (x : E) : F :=
  (ρ x)⁻¹ • ∑ i, (-1 : ℝ) ^ (v i).length •
    iteratedFDeriv ℝ (v i).length (fun y => ρ y • ((a i y)†) (w y)) x (v i).get

end Published.DifferentialOperator
