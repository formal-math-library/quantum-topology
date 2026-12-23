/-
Smooth unit-speed curves in a subset of a normed space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Unit-speed curves

A smooth curve is parametrised by arc length when its velocity has norm one.  Mathlib's
`HasUnitSpeedOn` is the corresponding condition on lengths, for maps into any metric space.

## Main definitions

* `Published2.UnitSpeedCurve.IsUnitSpeed S J γ`: the map `γ` is a smooth unit-speed curve in the
  set `S`, with parameters in `J`.
-/

open scoped ContDiff

namespace Published2.UnitSpeedCurve

/-- A smooth unit-speed curve in a subset `S` of a normed space, such as a surface in `ℝ³`: a map
`γ` that is smooth on the set `J` of parameters, takes values in `S` there, and has velocity of
norm one at every parameter.

See more: standard textbooks
Convention: the velocity is the derivative within `J`, one-sided at an endpoint of an interval. -/
structure IsUnitSpeed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) (J : Set ℝ)
    (γ : ℝ → E) : Prop where
  /-- The curve is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ γ J
  /-- The curve stays in `S`. -/
  mapsTo : Set.MapsTo γ J S
  /-- The velocity has norm one. -/
  norm_derivWithin : ∀ t ∈ J, ‖derivWithin γ J t‖ = 1

end Published2.UnitSpeedCurve
