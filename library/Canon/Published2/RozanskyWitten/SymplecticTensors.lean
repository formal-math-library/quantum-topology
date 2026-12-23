/-
The inverse of a holomorphic symplectic form, and curvature and torsion with lowered index.
-/
import Canon.Published2.HolomorphicConnection.Torsion
import Canon.RozanskyWitten.WeightSystem

/-!
# Tensors of a complex manifold with a holomorphic symplectic form

A holomorphic symplectic form `σ` identifies vectors with covectors.  Its components in a chart form
an invertible matrix, whose inverse is the matrix of the bivector `σ⁻¹`.  With `σ` the vector index
of the curvature and of the torsion of a connection is lowered, which makes them covariant tensors
of rank three.

## Main definitions

* `Published2.RozanskyWitten.inverseForm σ hσ a z`: the components of `σ⁻¹` in the chart at `a`.
* `Published2.RozanskyWitten.loweredCurvature σ Γ hΓ`: the (1,1)-part of the curvature with its
  vector index lowered.
* `Published2.RozanskyWitten.loweredTorsion σ Γ hΓ`: the torsion with its vector index lowered.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.RozanskyWitten

open Manifold HolomorphicConnection

section Euclidean

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℂ (Fin m)) Y]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y]

/-- The **inverse of a holomorphic symplectic form**: the matrix `ε^{ij}` of the bivector `σ⁻¹` at
the point with the coordinates `z` in the chart at `a`, the inverse of the matrix `ε_{ij}` of the
components of `σ` in that chart.

See more: rozansky-witten-hyper-kahler-geometry p.9
See more: kapranov-rozansky-witten-invariants p.26
Convention: `ε^{ij} ε_{jk} = δ^i_k`; the form need only be holomorphic and nondegenerate; meant for coordinates `z` of points of the chart. -/
def inverseForm (σ : (y : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 2]→L[ℂ] ℂ)
    (_hσ : IsNondegenerateHolomorphicTwoForm σ) (a : Y) (z : EuclideanSpace ℂ (Fin m)) :
    Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.of fun i j => twoFormInChart a σ z
    ![EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)])⁻¹

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The **curvature with lowered index**: the part of type `(1, 1)` of the curvature of a connection
of type `(1, 0)`, as a form of type `(0, 1)` with values in covariant tensors of rank three.  It
sends `u` to `(v₀, v₁, v₂) ↦ σ (v₀, R_u (v₁, v₂))`, where `R_u = ∂̄_u Γ`.

See more: rozansky-witten-hyper-kahler-geometry p.45
See more: kapranov-rozansky-witten-invariants p.28
Convention: the lowered index is the first slot, the direction of the connection the second; any 2-form `σ` may lower the index; the hypothesis does not enter the value. -/
def loweredCurvature (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)
    (Γ : X → E →L[ℂ] E →L[ℂ] E) (_hΓ : IsConnectionOneZero Γ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] CovariantTensor E 3 :=
  _root_.RozanskyWitten.thetaForm σ Γ

/-- The **torsion with lowered index** of a connection of type `(1, 0)`: the tensor field that sends
`(v₀, v₁, v₂)` to `σ (v₀, T (v₁, v₂))`, where `T` is the torsion.

See more: standard textbooks
Convention: the lowered index is the first slot; any 2-form `σ` may lower it. -/
def loweredTorsion (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)
    (Γ : X → E →L[ℂ] E →L[ℂ] E) (hΓ : IsConnectionOneZero Γ) (x : X) : CovariantTensor E 3 :=
  _root_.RozanskyWitten.lowerIndex (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x)
    (show E →L[ℂ] E →L[ℂ] E from torsion Γ hΓ x)

end Published2.RozanskyWitten

end
