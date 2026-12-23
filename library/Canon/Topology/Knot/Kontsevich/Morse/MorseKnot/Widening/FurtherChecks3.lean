import Canon.Topology.Knot.Kontsevich.Morse.MorseKnot

namespace ParametrizedKnot

open Real
open scoped ContDiff

variable (f : ParametrizedKnot)

/-- The height `θ ↦ x₂(f(e^{iθ}))` of a parametrized knot is smooth (`C^∞`), in the module
`Canon.Topology.Knot.Kontsevich.Morse.MorseKnot`: it is the third coordinate of the smooth map
`θ ↦ f(e^{iθ})`.
Catalogue: qt-def-morse-knot. -/
theorem contDiff_height_due2 : ContDiff ℝ ∞ f.height :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp f.contDiff'

/-- The height `θ ↦ x₂(f(e^{iθ}))` of a parametrized knot, in the module
`Canon.Topology.Knot.Kontsevich.Morse.MorseKnot`, is `2π`-periodic in `θ`, since
`e^{i(θ + 2π)} = e^{iθ}`.
Catalogue: qt-def-morse-knot. -/
theorem height_periodic_due2 : Function.Periodic f.height (2 * π) := fun θ => by
  simp only [height, Circle.exp_add_two_pi]

end ParametrizedKnot
