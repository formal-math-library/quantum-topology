/-
Diagrams of Montesinos links.
-/
import Canon.Diagram.Montesinos

/-!
# Montesinos diagrams

A Montesinos link is the cyclic sum of rational tangles: these are placed in a row, and the row is
closed up by the numerator closure.  Each tangle is drawn by a continued fraction of its slope.

## Main definition

* `Published3.montesinosDiagram`: the link diagram of a list of continued fractions.
-/

namespace Published3

/-- The Montesinos diagram of a list of continued fractions, the cyclic sum of the rational tangles
`T₁, …, Tᵣ` that they draw: the tangles are placed in a row from left to right, where the right ends
of a tangle are joined to the left ends of the next one, and the numerator closure of the row joins
its two outer top ends and its two outer bottom ends.  In the diagram of the tangle of a continued
fraction `[a₀, a₁, …, aₙ]`, of slope `a₀ + 1/(a₁ + 1/(… + 1/aₙ))`, there are, from the outside
inwards, `|a₀|` crossings in a horizontal band, `|a₁|` in a vertical band, and so on.

See more: fkp-guts-surfaces-colored p.116
See more: fkp-guts-surfaces-colored p.117
Convention: any integers are allowed as entries, so also tangles of integral or infinite slope, which the source leaves out to avoid trivial sums; in a band of positive entry the overcrossing strands have positive slope; the cyclic sum of no tangles is two circles. -/
def montesinosDiagram (a : List (List ℤ)) : Diagram.PD := Diagram.closedRow a

end Published3
