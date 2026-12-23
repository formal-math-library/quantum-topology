/-
The cycles of the reduced Khovanov complex of a link diagram with a marked point.
-/
import Canon.Khovanov.Reduced

/-!
# Cycles of the reduced Khovanov complex

The reduced Khovanov homology `KhovanovB.reducedHomology R D o p i j` of an oriented link diagram
with a marked arc is a quotient of a submodule of the free module on the enhanced states whose
marked circle is labelled `1`.  This file names that submodule; for the unreduced complex the
same is done by `KhovanovB.shiftedCycles`.

## Main definitions

* `Published3.Khovanov.reducedCycles R D o p i j`: the cycles of homological degree `i` and
  quantum degree `j`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

/-- The cycles of homological degree `i` and quantum degree `j` of the reduced Khovanov complex of
the diagram `D` with the orientation `o` and a marked point on the arc `p`, over the commutative
ring `R`: the chains of that bidegree which the reduced differential sends to zero.  The reduced
complex is the Khovanov complex in which the factor `V` of the marked circle is replaced by
`V / ⟨v₋⟩`.  With `n₊` positive and `n₋` negative crossings, the chains of bidegree `(i, j)` are
those of height `i + n₋` and of degree `j - n₊ + 2 n₋`, where the marked circle is not counted.

See more: kronheimer-mrowka-unknot-detector p.122
See more: ozsvath-szabo-branched-double-covers p.30
Convention: the gradings are those of `KhovanovB.reducedHomology`, whose elements are the classes of these cycles; the differential raises the homological degree; `R` is any commutative ring. -/
def reducedCycles (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge) (i j : ℤ) :
    Submodule R (ReducedState D p → R) :=
  LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p
    (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)

end Published3.Khovanov
