import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Change of angle and winding numbers of paths in the plane

Along a continuous path that stays off a point of the plane, the angle under which the moving point
is seen from the fixed one can be chosen continuously. Its total change does not depend on the
choice. For a closed path it is a multiple of `2π`, and the factor is the winding number of the path
about the point.

## Main definitions

* `Published2.Winding.angleChange γ`: the total change of angle along a path in the unit circle.
* `Published2.Winding.logChange γ`: the change of a continuous logarithm along a path in the plane
  that misses the origin.
* `Published2.Winding.windingNumber q γ`: the winding number about `q` of a path in the plane that
  misses `q`.
-/

open scoped unitInterval Real

namespace Published2.Winding

/-- The **total change of angle** along a continuous path `γ` in the unit circle: the difference
`θ 1 - θ 0` for a continuous real function `θ` on `[0, 1]` with `γ t = e ^ (i θ t)`. Such a function
exists, and two of them differ by a constant. The one used here starts at the argument of `γ 0`.

See more: standard textbooks
Convention: the counterclockwise direction is positive, and a full turn counts `2π`. -/
noncomputable def angleChange (γ : C(I, Circle)) : ℝ :=
  Circle.isCoveringMap_exp.liftPath γ (Complex.arg (γ 0)) (Circle.exp_arg _).symm 1 -
    Complex.arg (γ 0)

/-- The **change of a continuous logarithm** along a continuous path `γ` in the plane that misses
the origin: the difference `l 1 - l 0` for a continuous complex function `l` on `[0, 1]` with
`exp (l t) = γ t`. Such a function exists, and two of them differ by a constant. The one used here
starts at the principal logarithm of `γ 0`. For a piecewise smooth path this is the integral of
`dz / z` along it.

See more: standard textbooks -/
noncomputable def logChange (γ : C(I, {z : ℂ // z ≠ 0})) : ℂ :=
  Complex.isCoveringMap_exp.liftPath γ (Complex.log (γ 0))
    (Subtype.ext (Complex.exp_log (γ 0).2).symm) 1 - Complex.log (γ 0)

/-- The **winding number** `W(γ, q)` of a continuous path `γ` in the plane about a point `q` that it
misses: the total change of the angle under which `γ t` is seen from `q`, that is, of the imaginary
part of a continuous logarithm of `γ t - q`, divided by `2π`. For a closed path it is an integer. The
winding number of a chain of arcs `∑ i, n i • γ i` is the sum `∑ i, n i * W(γ i, q)`, an integer for a
cycle.

See more: standard textbooks
Convention: the counterclockwise direction is positive; for a path that is not closed the winding number is a real number, the part of a full turn that the path makes about `q`. -/
noncomputable def windingNumber (q : ℂ) (γ : C(I, {z : ℂ // z ≠ q})) : ℝ :=
  (logChange ⟨fun t => ⟨γ t - q, sub_ne_zero.2 (γ t).2⟩, by fun_prop⟩).im / (2 * π)

end Published2.Winding
