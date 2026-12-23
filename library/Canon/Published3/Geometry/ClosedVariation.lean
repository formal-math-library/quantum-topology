/-
Variations of a closed curve and their variation fields.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Variations of closed curves

A variation of a closed curve `c` in a manifold is a family of closed curves `f s`, for `s` near
`0`, which depends differentiably on `s` and begins with `f 0 = c`.  Its variation field is the
vector field along `c` with which the points of the curve set off.

A closed curve is a map of the real line with a period `a > 0`.

## Main definitions

* `Published3.IsClosedVariation I k a c f`: the family `f` is a variation of class `C^k` of the
  closed curve `c` of period `a`.
* `Published3.variationField I f`: the variation field of the family `f`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The family `f` of curves in the manifold `M` is a **variation** of class `C^k` of the closed
curve `c` with period `a > 0`, through closed curves: it begins with `f 0 = c`, and for all
parameters `s` of an interval about `0` the curve `f s` has the period `a`, the point `f s t` being
a function of class `C^k` of `s` and `t`.

See more: standard notion (variations of a closed geodesic through closed curves)
See more: Gorodski, Riemannian geometry lecture notes (MAT5771), Chapter 5: Variational calculus,
Section 5.3
Convention: a closed curve is given on the whole line, with its period; only the members near `0` of the family matter. -/
structure IsClosedVariation (k : ℕ∞ω) (a : ℝ) (c : ℝ → M) (f : ℝ → ℝ → M) : Prop where
  period_pos : 0 < a
  zero : f 0 = c
  exists_contMDiffOn : ∃ ε > 0, (∀ s ∈ Set.Ioo (-ε) ε, Function.Periodic (f s) a) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I k (Function.uncurry f) (Set.Ioo (-ε) ε ×ˢ Set.univ)

/-- The **variation field** of the family `f` of curves: the vector field along the curve `f 0`
whose value at the parameter `t` is the velocity at `s = 0` of the curve `s ↦ f s t`.

See more: Gorodski, Riemannian geometry lecture notes (MAT5771), Chapter 5: Variational calculus,
Section 5.3
Convention: where the family is not differentiable in `s` the field has the default value `0`. -/
noncomputable def variationField (f : ℝ → ℝ → M) (t : ℝ) : TangentSpace I (f 0 t) :=
  mfderiv 𝓘(ℝ, ℝ) I (fun s => f s t) 0 (1 : ℝ)

end Published3
