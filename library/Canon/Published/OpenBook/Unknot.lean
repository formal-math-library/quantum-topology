/-
The fibration of the complement of the unknot in the three-sphere by discs.
-/
import Canon.Knot.SphereUnknot
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The open book of the three-sphere whose binding is the unknot

With the complex coordinates `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃` of `ℝ⁴ = ℂ²` the standard unknot
`U` of the 3-sphere is the great circle `z₂ = 0`.  The argument of `z₂` fibres the complement of
`U` over the circle.  The fibre over an angle is an open hemisphere of a great 2-sphere, a disc with
boundary `U`.

## Main definition

* `Published.OpenBook.unknotFibration`: the map `z₂ / |z₂|` from `S³ ∖ U` to the circle.
-/

namespace Published.OpenBook

/-- The *angular fibration* of the complement of the standard unknot `U` of the 3-sphere: the map
`S³ ∖ U → S¹` that takes a point `(z₁, z₂)` of the unit sphere of `ℂ²`, with `z₂ ≠ 0`, to
`z₂ / |z₂|`, written here as `exp (iθ)` with `θ` the argument of `z₂`.  Together with its binding
`U` it is the trivial open book of the 3-sphere, the one whose pages are discs.

See more: standard textbooks
Convention: `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`, the unknot being the great circle `z₂ = 0`; the angle increases in the direction in which `z₂` turns counterclockwise. -/
noncomputable def unknotFibration (x : ↥(Knot.sphereUnknotᶜ)) : Circle :=
  Circle.exp (Complex.arg ⟨x.1.1 2, x.1.1 3⟩)

end Published.OpenBook
