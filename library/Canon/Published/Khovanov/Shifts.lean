/-
The height shift and the degree shift of the Khovanov complex of an oriented link diagram.
-/
import Canon.Published.LinkDiagram.SignedCrossings

/-!
# The shifts in the normalisation of Khovanov homology

The Khovanov bracket `⟦D⟧` of a link diagram `D` does not see the orientation of the link, and
its homology changes under the Reidemeister moves.  The Khovanov complex of the oriented diagram
is the bracket moved in both gradings, `⟦D⟧[-n₋]{n₊ - 2n₋}`, by two integers that are read off
the numbers `n₊` and `n₋` of the positive and of the negative crossings.

## Main definitions

* `Published.Khovanov.heightShift D o`: the integer `-n₋`, added to the height.
* `Published.Khovanov.degreeShift D o`: the integer `n₊ - 2n₋`, added to the degree.
-/

namespace Published.Khovanov

open Diagram

/-- The height shift of an oriented link diagram in Khovanov homology: the integer `-n₋`, for the
number `n₋` of negative crossings.  A chain of height `r` in the Khovanov bracket of the diagram
has the homological degree `r - n₋` in its Khovanov complex.

See more: bar-natan-khovanov-2002 p.4
Convention: `[s]` raises the height by `s`, as in the source; a diagram is a code `Diagram.PD`, whose crossings are positive or negative by `Diagram.PD.sign`. -/
def heightShift (D : PD) (o : D.Orientation) : ℤ :=
  -(LinkDiagram.numNegative D o : ℤ)

/-- The degree shift of an oriented link diagram in Khovanov homology: the integer `n₊ - 2n₋`, for
the numbers `n₊` of positive and `n₋` of negative crossings.  A chain of degree `m` in the
Khovanov bracket of the diagram has the quantum degree `m + n₊ - 2n₋` in its Khovanov complex.

See more: bar-natan-khovanov-2002 p.4
Convention: `{l}` raises the degree by `l`, as in the source, where `v₊` has degree `1` and `v₋` degree `-1`; a diagram is a code `Diagram.PD`, whose crossings are positive or negative by `Diagram.PD.sign`. -/
def degreeShift (D : PD) (o : D.Orientation) : ℤ :=
  (LinkDiagram.numPositive D o : ℤ) - 2 * (LinkDiagram.numNegative D o : ℤ)

end Published.Khovanov
