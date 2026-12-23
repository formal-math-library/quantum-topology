/-
Holomorphic families of lines and their curvature.
-/
import Canon.Published3.Complex.FubiniStudyForm
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Holomorphic families of lines

A family of lines in a complex vector space `V`, indexed by the points of a complex manifold `X`, is
a map of `X` into the projective space of `V`.  It is holomorphic when the lines are spanned locally
by holomorphic functions with values in `V`.

## Main definitions

* `Published3.IsHolomorphicLine E L`: the lines `L x` depend holomorphically on `x`.
* `Published3.IsHolomorphicLine.curvatureForm`: the pull-back of the Fubini–Study form along `L`.
-/

open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type*} [NormedAddCommGroup V]

variable (E) in
/-- The lines `L x` of the vector space `V` **depend holomorphically** on the point `x` of a complex
manifold modelled on `E`: near every point they are spanned by the values of a holomorphic function
`v` with values in `V`.  Then `L` is a holomorphic map into the projective space of `V`, and the
lines form a holomorphic line subbundle of the trivial bundle with the fibre `V`.

Original citation: Griffiths, Harris, Principles of Algebraic Geometry.
See more: standard notion (Schnell, Complex Manifolds) -/
def IsHolomorphicLine [NormedSpace ℂ V] (L : X → ℙ ℂ V) : Prop :=
  ∀ x, ∃ v : X → V, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x ∧
    ∀ᶠ y in 𝓝 x, (L y).submodule = Submodule.span ℂ {v y}

/-- **The curvature form** of a holomorphic family of lines in a Hermitian vector space: the
pull-back of the Fubini–Study form of the projective space.  Near a point it is
`(i / 2π) ∂ ∂̄ log ‖v‖²` for any holomorphic function `v` whose values span the lines.

Original citation: Griffiths, Harris, Principles of Algebraic Geometry.
See more: standard notion (Schnell, Complex Manifolds (lecture notes, Fall 2024), (9.8); Nicolaescu, Lectures
on the Geometry of Manifolds, Example 12.2.22)
Convention: the sign is that of the dual of the line bundle with the fibres `L x`, so that the form is positive. -/
def IsHolomorphicLine.curvatureForm [IsManifold 𝓘(ℂ, E) ω X] [InnerProductSpace ℂ V]
    {L : X → ℙ ℂ V} (hL : IsHolomorphicLine E L) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
  fubiniStudyForm E (hL x).choose x

end Published3

end
