/-
The standard pictures of the two smoothings of a crossing of a framed link.
-/
import Canon.Skein.Module

/-!
# The two smoothings of the standard crossing

The Kauffman bracket skein relation compares a framed link which shows a crossing in a ball with two
links which show there one of the two smoothings of the crossing.  This file names the standard
pictures of the smoothings, two subsets of a horizontal plane of `ℝ³`.

## Main definitions

* `Published2.KauffmanBracket.smoothingModel s`: the standard picture of the smoothing `s`.
-/

namespace Published2

namespace KauffmanBracket

/-- The **standard picture of a smoothing of a crossing**, or smooth resolution: two flat bands of
the plane `z = 0` of `ℝ³` which join the four ends of the standard crossing, two by two and without
crossing each other.  The crossing has an upper band along the `x`-axis and a lower band along the
`y`-axis.  For `s` `false` it is the `+1` resolution, the smoothing `L₀` with the coefficient `A` in
the skein relation, one band of which joins the ends on the positive `x`-axis and on the negative
`y`-axis; for `s` `true` it is the `-1` resolution, the smoothing `L∞` with the coefficient `A⁻¹`,
one band of which joins the ends on the positive half axes.

See more: fkl-unicity p.11
See more: przytycki-fundamentals-kbsm p.5
See more: frohman-gelca-torus p.2
Convention: the pictures are seen from positive third coordinate; they are fixed subsets of `ℝ³`, of which a link shows the part in the standard ball. -/
def smoothingModel (s : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  if s then Skein.inftySmoothing else Skein.zeroSmoothing

end KauffmanBracket

end Published2
