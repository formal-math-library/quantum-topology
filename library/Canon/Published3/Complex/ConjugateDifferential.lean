import Canon.Lemmas.Manifold.ComplexModel
import Canon.Manifold.DifferentialForm

/-!
# The operator `d^c`

On the differential forms of a complex manifold the exterior derivative `d` has a companion `d^c`,
its conjugate by the complex structure. Both are real operators, and `d d^c = 2 i ∂ ∂̄`.

## Main definitions

* `Published3.dc η`: the form `d^c η`.
-/

open scoped Manifold ContDiff
open Complex (I)

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}

/-- The form `η` with all its arguments multiplied by the complex number `c`. -/
def scaleArguments (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V := fun x =>
  show E [⋀^Fin q]→L[ℝ] V from
    (show E [⋀^Fin q]→L[ℝ] V from η x).compContinuousLinearMap (c • ContinuousLinearMap.id ℝ E)

/-- The operator **`d^c = J⁻¹ d J`** on the differential forms of a complex manifold, where `J`
multiplies all arguments of a form by `i`. On a function `f` it is the one-form `v ↦ -df (i v)`, and
on complex valued forms it is `i (∂̄ - ∂)`.

See more: Viaclovsky, Math 245B, Topics in Differential Geometry (2020), §3.2, (3.24) and Proposition
3.5
Convention: there is no factor `1 / 2` or `1 / 4π` in front; the forms have values in any real normed space; meant for smooth forms, as for a form that is not differentiable the derivative `d` reads zero. -/
def dc [IsManifold 𝓘(ℂ, E) ω X] (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] V :=
  scaleArguments (-I) (Manifold.extDeriv 𝓘(ℝ, E) (scaleArguments I η))

end Published3
