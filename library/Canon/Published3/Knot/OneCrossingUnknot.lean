/-
An unknot whose diagram has one crossing.
-/
import Canon.Lemmas.Knot.Curl

/-!
# The one-crossing unknot

A circle twisted once is an unknot whose diagram is a figure eight, a closed curve that crosses
itself once.  It is the simplest example of a diagram with a crossing, and the one on which the
first Reidemeister move is seen: the crossing can be undone.

## Main definition

* `Published3.oneCrossingUnknot`: the unknot on the figure eight, with a positive or a negative
  crossing.
-/

open scoped Manifold

noncomputable section

namespace Published3

/-- The **one-crossing unknot**: a knot of `ℝ³` that is an unknot and that is seen from above as a
figure eight, with a single crossing.  It is the curve `t ↦ (cos t, sin 2t, sin t)`, whose crossing
is positive, or its mirror image `t ↦ (cos t, sin 2t, -sin t)`, whose crossing is negative.

See more: lipshitz-sarkar-khovanov-homotopy-type p.58
Convention: the crossing of the source's picture is negative; here the argument tells whether the crossing is positive. -/
def oneCrossingUnknot (positive : Bool) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  if positive then Knot.curl else Knot.curl.mirror

end Published3
