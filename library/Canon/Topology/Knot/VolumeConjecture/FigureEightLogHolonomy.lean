/-
The logarithmic holonomy parameters of the figure-eight knot complement glued from two ideal
tetrahedra.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace FigureEightKnot

/-- The log-holonomy parameters `(u, v)` of the complement of the figure-eight knot, glued from
two ideal hyperbolic tetrahedra with complex shapes `z` and `w` subject to the gluing equation
`z w (z - 1) (w - 1) = 1`:
`u = log x = log (w (1 - z))` and `v = 2 log (z (1 - z))`,
where `log` is the principal branch of the complex logarithm.  The first component of the pair
is `u` and the second is `v`.

See more: murakami-intro-volume-conjecture p.33
See more: murakami-intro-volume-conjecture p.32 -/
noncomputable def logHolonomy (z w : ℂ) (_gluing : z * w * (z - 1) * (w - 1) = 1) : ℂ × ℂ :=
  (Complex.log (w * (1 - z)), 2 * Complex.log (z * (1 - z)))

end FigureEightKnot
