/-
Open tubes in space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Open tubes in space

An open tubular neighbourhood of a knot in three-space, given with its parametrisation by the open
solid torus `S¹ × ℝ²`.  For tubes around the components of a smooth link of any 3-manifold see
`Knot.Tube`; here the class of differentiability is a parameter.

## Main definitions

* `Published3.IsOpenTube r T`: the map `T` is an open tube of class `C^r`.
-/

namespace Published3

/-- The map `T` of `ℝ × ℂ` is an *open tube* of class `C^r` in space, an embedding of the open solid
torus `S¹ × ℝ²` of class `C^r`.  Its image is an open tubular neighbourhood of the knot
`t ↦ T (t, 0)`, its core.

See more: purcell-hyperbolic-knot-theory p.14
Convention: the circle is `ℝ` modulo `2π` and the plane is `ℂ`; the closed solid torus `S¹ × D²` of the source is the part over the closed unit disc; the class of differentiability is `r ≥ 1`. -/
structure IsOpenTube (r : WithTop ℕ∞) (T : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The map is `r` times continuously differentiable. -/
  contDiff : ContDiff ℝ r T
  /-- The map has period `2π` in the first variable. -/
  periodic : ∀ t w, T (t + 2 * Real.pi, w) = T (t, w)
  /-- The derivative is injective at every point. -/
  injective_fderiv : ∀ p, Function.Injective (fderiv ℝ T p)
  /-- Distinct points of the solid torus have distinct images. -/
  injective : ∀ p p', T p = T p' → p.2 = p'.2 ∧ ∃ k : ℤ, p.1 - p'.1 = k * (2 * Real.pi)

end Published3
