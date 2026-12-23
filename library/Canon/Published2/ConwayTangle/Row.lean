/-
The sum of several tangle diagrams with four ends.
-/
import Canon.Diagram.TangleSum

/-!
# Rows of tangle diagrams

Tangle diagrams with four ends are placed in a row from left to right, and neighbours are joined by
the sum of tangles (`Diagram.tangleSum`).  Montesinos links are the numerator closures of such rows
of rational tangles.

## Main definitions

* `Published2.ConwayTangle.row T`: the sum `T₁ + ⋯ + Tᵣ` of the tangle diagrams of a list.
-/

namespace Published2.ConwayTangle

/-- The **sum of a list of tangle diagrams** `T₁, …, Tᵣ` with four ends: the tangle diagram
`T₁ + ⋯ + Tᵣ`, in which `T₁` is the leftmost one, and the two right ends of each diagram are joined
to the two left ends of the next one.

See more: fkp-guts-surfaces-colored p.116
Convention: the sum of no diagrams is the tangle `0`, whose arcs join the top ends and the bottom ends. -/
def row (T : List (TangleB.PD 2 2)) : TangleB.PD 2 2 :=
  T.foldr Diagram.tangleSum Diagram.zeroTangle

end Published2.ConwayTangle
