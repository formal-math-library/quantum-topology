import Canon.Published3.ColoredJones.DownwardStateSum

/-!
# The rotation number of a component of a link diagram

The direction of a closed curve in the plane makes a whole number of turns on the way once around
the curve.  For a component of a downward link diagram this number is a sum over its local maxima
and minima, each of which makes half a turn.

## Main definitions

* `Published3.DownwardDiagram.rotationNumber X d`: the rotation number of the component of `X` that
  leaves a crossing at the dart `d`.
-/

namespace Published3.DownwardDiagram

/-- The **rotation number** of the component of the downward diagram `X` that leaves a crossing at
the dart `d`: the number of full turns, counterclockwise, that its direction makes on the way once
around the component.  Each local maximum or minimum of the component contributes `1 / 2` if it
turns counterclockwise and `-1 / 2` if it turns clockwise, and the contributions along an arc are
recorded in `X.turns`.  From a dart `e` the component runs along the arc to its other end and across
the crossing there, so the sum runs over the darts at which it leaves its crossings.

See more: gaiotto-witten-knot-invariants-four p.68
See more: garoufalidis-le-nahm-sums p.12
Convention: the component is run through in the direction in which it leaves the crossing at `d`; turns are counted counterclockwise. -/
def rotationNumber (X : DownwardDiagram) (d : X.toPD.Dart) : ℤ :=
  ∑ e with (X.toPD.oppPerm * X.toPD.edgePerm).SameCycle d e, X.turns e

end Published3.DownwardDiagram
