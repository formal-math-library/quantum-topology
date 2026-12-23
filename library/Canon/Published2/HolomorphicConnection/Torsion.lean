/-
The torsion of a connection on the holomorphic tangent bundle of a complex manifold.
-/
import Canon.Manifold.AtiyahClass

/-!
# The torsion of a connection of type `(1, 0)`

A smooth connection on the holomorphic tangent bundle of a complex manifold whose part of type
`(0, 1)` is `∂̄` is given by its Christoffel symbols `Γ x` at every point `x` in the preferred chart
at `x` (`Manifold.IsConnectionOneZero`).  Its torsion is the vector valued 2-form
`(u, v) ↦ ∇_u v - ∇_v u - [u, v]`.  For coordinate fields the bracket vanishes, so the torsion is
the antisymmetric part of the symbols, in one chart as in all others.

## Main definitions

* `Published2.HolomorphicConnection.torsion Γ hΓ`: the torsion of the connection `Γ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.HolomorphicConnection

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The **torsion** of a smooth connection on the holomorphic tangent bundle of a complex manifold
whose part of type `(0, 1)` is `∂̄`: the section of `Λ²(T*) ⊗ T` which at the point `x` sends `u`
and `v` to `Γ x (u, v) - Γ x (v, u)`, where `Γ x` are the Christoffel symbols of the connection at
`x` in the preferred chart at `x`.

See more: kapranov-rozansky-witten-invariants p.6
See more: standard textbooks
Convention: `∇_u v - ∇_v u - [u, v]`, without a factor; the direction is the first argument of the symbols; the hypothesis fixes which families of symbols are connections and does not enter the value. -/
def torsion (Γ : X → E →L[ℂ] E →L[ℂ] E) (_hΓ : IsConnectionOneZero Γ) (x : X) :
    TangentSpace 𝓘(ℂ, E) x →L[ℂ] TangentSpace 𝓘(ℂ, E) x →L[ℂ] TangentSpace 𝓘(ℂ, E) x :=
  show E →L[ℂ] E →L[ℂ] E from Γ x - (Γ x).flip

end Published2.HolomorphicConnection

end
