/-
The covariant derivative of type `(1, 0)` of tensor valued forms on a complex manifold.
-/
import Canon.Lemmas.Links2.HolomorphicConnection.Calculus

/-!
# The covariant derivative of tensor valued forms

Let `Γ` be a smooth connection on the holomorphic tangent bundle `T` of a complex manifold whose
part of type `(0, 1)` is `∂̄`.  Its part `∇` of type `(1, 0)` acts on the tensor powers of the
cotangent bundle by the product rule, and on the forms of type `(0, q)` with values in them by
`∂` of the coefficients, since `∂` kills the conjugates of holomorphic coordinates.  The direction
of the derivative is one more slot of the tensor: `∇` goes from forms with values in `(T*)^{⊗r}` to
forms with values in `(T*)^{⊗(r+1)}`.

## Main definitions

* `Published2.HolomorphicConnection.covariantDerivative Γ hΓ Φ hΦ`: the form `∇Φ`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.HolomorphicConnection

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {q r : ℕ}

/-- The **covariant derivative** `∇Φ` of a smooth form `Φ` of type `(0, q)` with values in the
covariant tensors of rank `r`, for a smooth connection on the holomorphic tangent bundle of a
complex manifold whose part of type `(0, 1)` is `∂̄`.  In the preferred chart at `x`, where `Γ x`
are the Christoffel symbols, the value at `x` in the direction `v` is `∂_v Φ`, the part of type
`(1, 0)` of the derivative of the coefficients, minus the sum over the slots of the tensor of `Φ x`
with `Γ x (v, ·)` applied to the argument in that slot.

See more: kapranov-rozansky-witten-invariants p.8
See more: standard textbooks
Convention: the direction is the first slot of the tensor `∇Φ` and no argument of the form; only forms with values in covariant tensors are taken; the hypotheses fix the domain and do not enter the value. -/
def covariantDerivative (Γ : X → E →L[ℂ] E →L[ℂ] E) (_hΓ : IsConnectionOneZero Γ)
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (_hΦ : IsSmoothTensorForm Φ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) := fun x =>
  show E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) from
    derivativeAt (Γ x) (fderiv ℝ (tensorFormInChart x Φ) (extChartAt 𝓘(ℂ, E) x x)) (Φ x)

end Published2.HolomorphicConnection

end
