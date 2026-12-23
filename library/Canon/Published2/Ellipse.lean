import Mathlib.Analysis.Complex.Norm

/-!
# Filled ellipses in the complex plane
-/

namespace Published2

/-- The closed **filled ellipse** with the foci `f` and `g` and the major semi-axis `a`: all points
of the complex plane whose distances to the two foci have a sum of at most `2 * a`. So it is an
ellipse together with its interior, when `2 * a` is greater than the distance of the foci. If
`2 * a` is equal to that distance, the set is the segment between the foci, and for smaller `a` it
is empty.

See more: standard notion (Apollonius of Perga, Conics, Book III, Proposition 52) -/
def filledEllipse (f g : ℂ) (a : ℝ) : Set ℂ :=
  {z | dist z f + dist z g ≤ 2 * a}

end Published2
