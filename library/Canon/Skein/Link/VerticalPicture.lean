/-
The local models of a Kauffman triple of vertically framed links.
-/
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Local pictures with the framing vertical

Inside the cube the first two coordinates are those of the surface and the third is the height.
A piece of link in general position with respect to the height is given by its core, and with
the vertical framing its ribbon is the band of the points lying straight above or below the core
within a fixed distance.  For the three cores of the Kauffman relation this gives the three
local pictures below.

## Main definitions

* `Kauffman.verticalBand C`: the vertical band of half-width `1/8` over the core `C`.
* `Kauffman.verticalPicture`: the vertical bands over the crossing and over its two smoothings.
-/

namespace Kauffman

/-- The vertical band over a core `C`: the points of the cube straight above or below a point of
`C`, at height distance at most `1/8` from it. -/
def verticalBand (C : Set SkeinCube) : Set SkeinCube :=
  {p | ∃ q ∈ C, p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ |p.1.2.2 - q.1.2.2| ≤ 1 / 8}

/-- The three pictures of a Kauffman triple in the standard cube, with the framing vertical:
`0` is the crossing, whose strand of slope `1/2` passes above, `1` is its A-smoothing and `2` is
its B-smoothing.  Each is the vertical band over the corresponding core.

See more: standard textbooks
See more: takenov-small-surfaces p.3
Convention: the crossing is drawn with the over strand along y = x/2, whose A-smoothing joins the ends with equal sign of x and whose B-smoothing those with equal sign of y, as for the bracket; band and framing vectors are not distinguished, and the bands have half-width 1/8. -/
def verticalPicture : Fin 3 → Set SkeinCube :=
  ![verticalBand crossingCore, verticalBand aSmoothingCore, verticalBand bSmoothingCore]

end Kauffman
