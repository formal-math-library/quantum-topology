import Canon.StrandChord.Operations

/-!
# The cut point of a circle

A chord diagram on `a` intervals and `c` circles is drawn on `a + c` lines, each circle being cut
open at one of its points.  Moving the cut point past an end point takes this end point round the
circle.  The series of chord diagrams in which the combinatorial Kontsevich integral of a
parenthesised tangle has its values are taken up to these moves
(`StandardForms.AssociatorIndependence.TangleSeries`).

## Main definitions

* `ParenthesizedTangle.rotate`: the end points on a circle moved one step round it.
-/

open StrandChord

namespace ParenthesizedTangle

variable {a c : ℕ}

/-- The end points of the diagram `D` on the line of the circle `j` moved one step around the
circle: the uppermost becomes the lowest. -/
def rotate (D : Diagram (Fin a ⊕ Fin c)) (j : Fin c) : Diagram (Fin a ⊕ Fin c) :=
  Diagram.ofRaw (D.chords.image (Sym2.map fun z => if z.1 = .inr j
    then (z.1, (z.2 + 1) % ((Raw.points D.chords).filter fun y => y.1 = .inr j).card) else z))

end ParenthesizedTangle
