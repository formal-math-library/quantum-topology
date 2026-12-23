/-
Closing a flat tangle from above by a crossingless matching.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.TemperleyLieb.Compose

/-!
# Closing a flat tangle from above

A flat tangle whose top end points are joined by the arcs of a crossingless matching consists of
arcs between its bottom end points and of circles.  Without the circles it is a crossingless
matching of the bottom end points.

## Main definitions

* `Published3.Khovanov.closeTop D s e`: this matching for the resolution `s` of the diagram `D`.
-/

namespace Published3.Khovanov

open KhovanovArc TangleB TemperleyLiebB

variable {m n : ℕ}

/-- The crossingless matching `y` of the `2 n` bottom end points of a flat tangle `b` for which the
mirror image `W(y)` is the composite `W(e) b` with all its circles removed, where `e` is a
crossingless matching of the `2 m` top end points of `b`.  The flat tangle `b` is given as the
resolution `s` of a diagram `D`.

See more: khovanov-functor-valued-tangles p.24
Convention: flat tangles without circles are given by the pairs of end points that their arcs join, so that isotopic ones are equal. -/
def closeTop (D : PD (2 * n) (2 * m)) (s : D.State) (e : Matching m) : Matching n :=
  ((D.pairing s (D.partner_isDiagram s)).comp (Diagram.flip e)).flip

end Published3.Khovanov
