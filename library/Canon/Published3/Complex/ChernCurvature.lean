/-
The curvature of a Hermitian holomorphic line bundle.
-/
import Canon.Manifold.Dolbeault
import Canon.Published3.Complex.HermitianLineBundle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The curvature of a Hermitian holomorphic line bundle

A Hermitian holomorphic line bundle has one connection that respects both its metric and its
holomorphic structure, the Chern connection.  In a holomorphic frame `e` it is given by the form
`∂ log |e|²`, so that its curvature is `∂̄∂ log |e|²`.

## Main definitions

* `Published3.HermitianLineBundle.curvature L`: the curvature of the Chern connection of `L`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.HermitianLineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- The curvature of the Chern connection of a Hermitian holomorphic line bundle, the two-form
`∂̄∂ log |e|² = -d ∂̄ log |e|²` for a local holomorphic frame `e`.  It does not depend on the frame,
and at every point the frame of the trivialisation chosen at that point is taken.

See more: standard notion (curvature of the Chern connection of a Hermitian holomorphic line bundle)
Convention: a complex valued form, purely imaginary; `i/2π` times it represents the first Chern class, and is positive for the Fubini–Study metric on `𝒪(1)`. -/
def curvature (L : HermitianLineBundle E M) :
    (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ := fun x =>
  -Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0)
      ((Real.log (L.normSq (L.core.indexAt x) y) : ℝ) : ℂ)) x

end Published3.HermitianLineBundle
