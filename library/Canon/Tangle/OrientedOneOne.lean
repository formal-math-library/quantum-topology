import Canon.Tangle.Basic

/-!
# Oriented (1,1)-tangles

An oriented `(1,1)`-tangle is a tangle in the slab between two horizontal planes with one
interval component and finitely many closed components, all oriented.  As for every tangle of the
source, two conditions make such tangles easy to put on top of one another: the interval joins
a fixed point of the bottom plane to the fixed point above it in the top plane, and near these
two points it is perpendicular to the planes.  The interval runs from the bottom to the top or
from the top to the bottom.

## Main definitions

* `TangleB.OrientedOneOne c`: the oriented `(1,1)`-tangles with `c` closed components, with the
  flag `upward` telling whether the interval runs from the bottom plane to the top plane.
-/

open Set

namespace TangleB

/-- An oriented `(1,1)`-tangle with `c` closed components: a tangle in the slab between the
planes `z = 0` and `z = 1`, with one interval component and `c` circle components, each oriented
by its parametrisation.

* The end points of the interval are fixed: they are the point `(p, 0)` of the bottom plane and
  the point `(p, 1)` above it in the top plane, where `p` is a fixed point of the horizontal
  plane.
* Near its two end points the interval is perpendicular to the two planes: it runs along the
  vertical line through `(p, 0)` and `(p, 1)`.
* The interval may be oriented either way: the flag `upward` is `true` when the interval is
  upward, running from its end point in the bottom plane to its end point in the top plane, and
  `false` when it is downward, running from the top plane to the bottom plane.

As a tangle, it is a proper smooth embedding of the interval and the circles: no other point
lies in the two planes.

See more: khovanov-functor-valued-tangles p.27
Convention: the slab `0 ≤ z ≤ 1` of `ℝ³` is the `TangleB` box of height 1 and any width; `p` is the midpoint `(width / 2, 0)` of its horizontal section; perpendicular near the ends is read as vertical there; a component is oriented by its parametrisation; `c` counts the circles; the tangle determines `upward`. -/
structure OrientedOneOne (c : ℕ) extends TangleB 1 c where
  /-- The slab lies between the planes `z = 0` and `z = 1`. -/
  height_eq : height = 1
  /-- Whether the interval component is upward. -/
  upward : Bool
  /-- The interval joins the two fixed points: it runs from the point of the bottom plane to the
  point of the top plane when it is upward, and from the point of the top plane to the point of
  the bottom plane otherwise. -/
  ends : if upward then arc 0 0 = (width / 2, 0, 0) ∧ arc 0 1 = (width / 2, 0, height)
    else arc 0 0 = (width / 2, 0, height) ∧ arc 0 1 = (width / 2, 0, 0)
  /-- Near its two end points the interval is perpendicular to the two planes: there it runs
  along the vertical line through the two fixed points. -/
  vertical : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < ε ∨ 1 - ε < t →
    (arc 0 t).1 = width / 2 ∧ (arc 0 t).2.1 = 0

end TangleB
