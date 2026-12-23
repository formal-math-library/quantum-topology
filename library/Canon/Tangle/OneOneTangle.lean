/-
(1,1)-tangles as tangles in a box: a tangle with one interval and some circles whose interval
joins a fixed point of the bottom plane to the point above it in the top plane.

Main declaration: `TangleB.IsOneOneTangle`.
-/
import Canon.Tangle.Isotopy

namespace TangleB

variable {c : ℕ}

/-- `T.IsOneOneTangle` says that the tangle `T`, made of one interval and `c` circles, is a
(1,1)-tangle: it lies between the planes `z = 0` and `z = 1`, and its interval starts at the
point `(p, 0)` of the lower plane and ends at the point `(p, 1)` of the upper plane, where `p` is
a fixed point of the horizontal plane.

As `T` is a tangle, a proper smooth embedding of the interval and the circles, no other point of
`T` lies in the two planes. Every component of `T` is oriented by its parametrisation: the
interval from its end point `(p, 0)` to its end point `(p, 1)`, and each circle in the direction
in which it is run, so that `T` is an oriented (1,1)-tangle; the (1,1)-tangle without
orientations is `T` up to the direction of its circles.

See more: murakami-murakami-colored-jones-volume p.3
Convention: the slab `ℝ² × Icc 0 1` is read as a box of height 1, any width, `y` between -1 and 1; the point `p` is the midpoint `(width / 2, 0)` of its horizontal section, where the source takes the origin of the plane; components are oriented by their parametrisation; the number `c` of circles is a parameter.
-/
def IsOneOneTangle (T : TangleB 1 c) : Prop :=
  T.height = 1 ∧ T.arc 0 0 = (T.width / 2, 0, 0) ∧ T.arc 0 1 = (T.width / 2, 0, 1)

end TangleB
