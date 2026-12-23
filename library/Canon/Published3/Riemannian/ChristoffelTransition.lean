/-
The transformation law of the Christoffel symbols.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The transformation law of the Christoffel symbols

A connection, for instance the Levi-Civita connection of a Riemannian metric, has Christoffel
symbols in each system of coordinates. The symbols in two systems determine the second derivative of
the change of coordinates.

## Main definition

* `Published3.Riemannian.christoffelTransition A Γ Γ'`: the second derivative of a change of
  coordinates with the derivative `A` that turns the symbols `Γ` into `Γ'`.
-/

namespace Published3.Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **right-hand side of the transformation law of the Christoffel symbols**: the bilinear map
`(u, v) ↦ A Γ(u, v) - Γ'(A u, A v)`, where `A` is the derivative of a change of coordinates at a
point and `Γ` and `Γ'` are the Christoffel symbols of a connection at this point, in the old and in
the new coordinates.  The law says that it is the second derivative of the change of coordinates: in
components, `∂²y^k/∂x^i∂x^j = ∑ Γ^l_ij ∂y^k/∂x^l - ∑ Γ'^k_lm ∂y^l/∂x^i ∂y^m/∂x^j`.

See more: standard notion (E. B. Christoffel, Über die Transformation der homogenen Differentialausdrücke zweiten Grades, 1869) -/
noncomputable def christoffelTransition (A : E →L[ℝ] F) (Γ : E →L[ℝ] E →L[ℝ] E)
    (Γ' : F →L[ℝ] F →L[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ E E F A).comp Γ - Γ'.bilinearComp A A

end Published3.Riemannian
