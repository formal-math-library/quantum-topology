/-
The crossingless pairing of the end points that a resolution of a plane tangle diagram gives.
-/
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Tangle.KauffmanBracket

/-!
# The pairing of the end points by a resolution

When every crossing of a plane diagram of a tangle is resolved, what is left is a diagram without
crossings.  With its closed curves removed it is a Temperley–Lieb diagram.

## Main definition

* `Published3.statePairing`: this Temperley–Lieb diagram.
-/

namespace Published3

/-- The Temperley–Lieb diagram of a resolution `s` of a plane tangle diagram `D` with `a` end points
on the bottom line and `b` end points on the top line.  At the crossings `c` with `s c = false` the
`0`-resolution is taken (Kauffman's `A`-smoothing, which joins each end of the strand in front to
the next end clockwise), at those with `s c = true` the `1`-resolution.  The result is a flat
tangle: arcs without crossings, which join the end points in pairs, and closed curves.  The closed
curves are removed and the crossingless pairing of the end points by the arcs is kept.

See more: khovanov-functor-valued-tangles p.29; khovanov-functor-valued-tangles p.12 -/
def statePairing {a b : ℕ} (D : TangleB.PD a b) (s : D.State) : TemperleyLiebB.Diagram a b :=
  D.pairing s (D.partner_isDiagram s)

end Published3
