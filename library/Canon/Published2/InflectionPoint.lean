import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Inflection points of a function along a curve

The slope of a function along a regular curve is its derivative with respect to arc length. At an
inflection point the slope is stationary.

## Main definitions

* `Published2.IsInflectionPoint f γ t`: the curve `γ` has an inflection point of `f` at `t`.
-/

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `f`, for instance the height, has an *inflection point* along the curve `γ` at the
time `t` if `γ` is regular there and the slope `(f ∘ γ)' / ‖γ'‖` of `f` along `γ` has the derivative
zero. So the second derivative of `f` with respect to the arc length of `γ` vanishes.

See more: standard textbooks
Convention: as usual for curves, where an inflection point is one of curvature zero, the second derivative need not change its sign. -/
def IsInflectionPoint (f : E → ℝ) (γ : ℝ → E) (t : ℝ) : Prop :=
  deriv γ t ≠ 0 ∧ HasDerivAt (fun s ↦ deriv (f ∘ γ) s / ‖deriv γ s‖) 0 t

end Published2
