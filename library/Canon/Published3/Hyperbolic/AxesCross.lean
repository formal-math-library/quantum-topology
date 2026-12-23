/-
Isometries of the hyperbolic plane whose axes cross.
-/
import Canon.Published3.Geometry.IsometryAxis
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Isometries with crossing axes

Two hyperbolic isometries of the hyperbolic plane have crossing axes if their axes, which are
geodesic lines, meet in exactly one point.

## Main definitions

* `Published3.Hyperbolic.AxesCross g h`: the axes of the isometries `g` and `h` cross.
-/

namespace Published3.Hyperbolic

open UpperHalfPlane

/-- The axes of the isometries `g` and `h` of the hyperbolic plane cross: both isometries have an
axis, and the two axes have exactly one point in common. An isometry of the plane has at most one
axis, so it does not matter how the axes are chosen.

Original citation: Beardon, The Geometry of Discrete Groups.
See more: standard notion (Mathews, The hyperbolic meaning of the Milnor-Wood inequality, arXiv:1006.5403,
Proposition 3.12(i))
Convention: the hyperbolic plane is the upper half-plane; isometries without an axis have no crossing, and neither have isometries with the same axis. -/
def AxesCross (g h : ℍ ≃ᵢ ℍ) : Prop :=
  ∃ c d : ℝ → ℍ, IsAxis g c ∧ IsAxis h d ∧ ∃! z, z ∈ Set.range c ∧ z ∈ Set.range d

end Published3.Hyperbolic
