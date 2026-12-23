import Canon.Lemmas.Manifold.ComplexModel
import Canon.Manifold.DifferentialForm

/-!
# Kähler forms

A Kähler form on a complex manifold is a symplectic form that fits the complex structure: it is the
imaginary part of a Hermitian metric on the tangent bundle.

## Main definitions

* `Published3.IsKahlerForm η`: the two-form `η` on a complex manifold is a Kähler form.
-/

open scoped Manifold ContDiff
open Complex (I)

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The real two-form `η` on the complex manifold `X` is a **Kähler form**: it is smooth and closed,
it does not change when both of its arguments are multiplied by `i`, and it is positive, that is,
`η (v, i v) > 0` for every tangent vector `v ≠ 0`.  Then `η (v, i w)` is a Riemannian metric on `X`,
the Kähler metric.

See more: standard textbooks
Convention: on `ℂⁿ` the form `∑ dxⱼ ∧ dyⱼ = (i / 2) ∑ dzⱼ ∧ dz̄ⱼ` is a Kähler form and its negative is none; the manifold is modelled on a complex normed space. -/
structure IsKahlerForm (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The form is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm 𝓘(ℝ, E) η
  /-- The form is closed. -/
  closed : Manifold.extDeriv 𝓘(ℝ, E) η = 0
  /-- The form is invariant under the complex structure. -/
  invariant (x : X) (v w : E) : η x ![I • v, I • w] = η x ![v, w]
  /-- The form is positive on complex lines. -/
  positive (x : X) (v : E) (hv : v ≠ 0) : 0 < η x ![v, I • v]

end Published3
