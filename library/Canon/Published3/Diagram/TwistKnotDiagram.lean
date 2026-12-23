/-
The standard diagrams of the twist knots.
-/
import Canon.Knot.DoubleTwist

/-!
# Twist knot diagrams

A twist knot has a diagram made of a clasp of two crossings and a band of half twists.  It is the
diagram of the double twist knot `J(2, l)`, see `Canon/Knot/DoubleTwist.lean`.  For an even number
`l = 2 p` of half twists it is the diagram `Knot.twistKnotDiagram p` with `p` full twists.

## Main definitions

* `Published3.twistKnotDiagram l`: the diagram of the twist knot `J(2, l)`.

A diagram `D` is the one of `J(2, l)` when `D.Iso (Published3.twistKnotDiagram l)`; directing the
knot makes it an oriented diagram.
-/

namespace Published3

/-- The standard **diagram of the twist knot** `J(2, l)`, for an integer `l`: two bands of half
twists at right angles, one of two right-handed half twists, the clasp, and one of `|l|` half
twists, right-handed if `l > 0` and left-handed if `l < 0`.  It has `|l| + 2` crossings, and it is
alternating when the bands have opposite handedness.

See more: le-tran-aj-conjecture p.3
See more: purcell-hyperbolic-knot-theory p.21
Convention: half twists are positive when right-handed, as for Hoste and Shanahan and in the first source, so `J(2, -2)` is the figure-eight knot and `J(2, 2)` the left-handed trefoil; `J(2, n)` of the second source is the alternating diagram, `J(2, -n)` here. -/
def twistKnotDiagram (l : ℤ) : Diagram.PD := Knot.doubleTwistDiagram 2 l

end Published3
