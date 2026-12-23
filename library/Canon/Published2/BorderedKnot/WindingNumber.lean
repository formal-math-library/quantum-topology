import Canon.BorderedKnot.KauffmanState

/-!
# Winding numbers of knot diagrams

An oriented knot diagram winds a certain number of times around each point of the plane that it
misses. The number can be read off a line through the point, from the directions of the strands on
one side of it.

## Main definitions

* `Published2.BorderedKnot.windingNumber D j t`: the winding number of the diagram `D` about the
  points of an interval.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot

/-- The winding number of the oriented knot diagram `D` about the points of the interval `t` of the
line `j`, which has `t` strands to its left: the number of these strands that run downwards minus
the number of those that run upwards.

See more: standard textbooks
Convention: counterclockwise is positive; line `j` is above row `j`, both counted from the top and from zero; beyond the diagram the value is zero. -/
def windingNumber (D : MarkedSlicedDiagram) (j t : ℕ) : ℤ :=
  let left := (D.dir.getD j []).take t
  left.count false - left.count true

end Published2.BorderedKnot
