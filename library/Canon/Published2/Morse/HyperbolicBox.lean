/-
Boxes around a critical point in which a gradient-like flow is the standard linear flow.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Hyperbolic boxes

Around a critical point of index `k` a gradient-like vector field is, in suitable coordinates
`(x, y)` with `k` components `x`, a multiple of the field `(-x, y)`. Its flow shrinks `x` and
stretches `y` exponentially.

## Main definition

* `Published2.Morse.IsHyperbolicBox I φ a r c`: the map `c` is such a system of coordinates for the
  flow `φ`, on a box of radius `r` and with the rate `a`.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]

/-- The map `c` from `E × F` to the manifold `M` is a **hyperbolic box** of radius `r` and rate `a`
for the flow `φ`, a system of coordinates in which the flow has the standard form of a gradient-like
flow near a critical point: on the box `‖x‖ < r`, `‖y‖ < r` it is injective and a local
diffeomorphism, and the flow is there the linear flow `(exp (-a t) x, exp (a t) y)` of the field
`a (-x, y)`. The contracting directions `E` have the index of the critical point as their dimension.

See more: standard textbooks
Convention: `a = 1` for the field `(-x, y)`, `a = 2` for the gradient of `|y|² - |x|²`. The radius is positive in use: for `r ≤ 0` the box is empty and nothing is asked. The flow is linear at all times after which the point is in the box; outside the box nothing is asked of the map. -/
structure IsHyperbolicBox {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ V H) (φ : ℝ → M → M) (a r : ℝ) (c : E × F → M) : Prop where
  /-- The coordinates are injective. -/
  injOn : InjOn c (ball 0 r)
  /-- The coordinates are smooth, with a smooth local inverse. -/
  isLocalDiffeomorphAt : ∀ p ∈ ball (0 : E × F) r, IsLocalDiffeomorphAt 𝓘(ℝ, E × F) I ∞ c p
  /-- In the coordinates the flow is linear. -/
  flow_eq : ∀ x y t, (x, y) ∈ ball (0 : E × F) r →
    (Real.exp (-a * t) • x, Real.exp (a * t) • y) ∈ ball (0 : E × F) r →
      φ t (c (x, y)) = c (Real.exp (-a * t) • x, Real.exp (a * t) • y)

end Published2.Morse
