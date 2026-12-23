import Canon.Tangle.KauffmanBracket
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# Resolutions of a tangle diagram

A resolution of a tangle diagram chooses, at every crossing, one of the two ways of replacing the
crossing by two arcs that do not cross: the `0`-resolution, Kauffman's `A`-smoothing, or the
`1`-resolution, the `B`-smoothing.  `TangleB.PD.resolution D s` is the diagram without crossings
that results.
-/

namespace TangleB

namespace PD

variable {a b : ℕ}

/-- The resolution of the tangle diagram `D` that takes the `0`-resolution at the crossings `c`
with `s c = false` and the `1`-resolution at the crossings with `s c = true`: the diagram without
crossings obtained by replacing every crossing by two arcs that join its four ends in pairs.

At a crossing the `0`-resolution is Kauffman's `A`-smoothing: it joins each end of the strand in
front to the next end clockwise, so that the two regions swept by the strand in front, when it is
turned counterclockwise onto the strand behind, become one region.  The `1`-resolution is the
other smoothing, which joins each end of the strand in front to the next end counterclockwise.
The resolved diagram has the end points of `D`; its arcs join each end point to the end point at
the other end of the curve of the resolution through it, and its closed components are the closed
curves of the resolution, those of `D` without crossings among them.

Convention: a diagram is a code `TangleB.PD`, a choice of resolutions a function from its crossings to `Bool` with `false` for the `0`-resolution and `true` for the `1`-resolution; the resolved diagram is recorded by the pairing of its end points and the number of its closed curves.

See more: khovanov-functor-valued-tangles p.29
See more: khovanov-functor-valued-tangles p.33
See more: khovanov-functor-valued-tangles p.29 -/
def resolution (D : PD a b) (s : D.Crossing → Bool) : PD a b where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (D.partner s p)
  edge_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · exact congrArg Sum.inr (D.partner_partner s p)
  edge_ne := by
    rintro (x | p)
    · exact x.1.elim0
    · exact fun h => D.partner_ne s p (Sum.inr_injective h)
  oddOver := fun c => c.elim0
  loops := D.numCircles s
  planar := D.isPlanar_partner s

end PD

end TangleB
