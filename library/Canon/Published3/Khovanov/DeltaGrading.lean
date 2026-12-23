/-
The delta-grading on the reduced Khovanov complex of an oriented link diagram.
-/
import Canon.Khovanov.QuantumGrading
import Canon.Khovanov.Reduced

/-!
# The delta-grading on the reduced Khovanov complex

The reduced Khovanov complex of an oriented link diagram with a marked arc has a homological and a
quantum grading.  Their combination `gr_q - 2 gr_h` is the `δ`-grading, which is constant along the
diagonals of slope two of the plane of the two gradings.

## Main definitions

* `Published3.Khovanov.reducedDeltaGrading R D o p c`: the chains of `δ`-degree `c`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

/-- The **`δ`-grading** `gr_δ = gr_q - 2 gr_h` on the reduced Khovanov complex of the diagram `D`
with the orientation `o` and a marked point on the arc `p`, with coefficients in `R`: its piece of
degree `c`, spanned by the generators `x` with `gr_q(x) - 2 gr_h(x) = c`.  The generators are the
enhanced states whose marked circle is labelled `v₊`.  In the reduced complex this label is not
counted: the quantum grading of such a generator is the one it has in the Khovanov complex minus
one.

See more: dowlin-spectral-sequence-khovanov p.2
Convention: the gradings are those of `KhovanovB.reducedHomology`, so the round circle has `δ`-degree 0; sources that put `δ = q/2 - h` have half of this degree; `R` is any commutative ring. -/
def reducedDeltaGrading (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge) (c : ℤ) :
    Submodule R (ReducedState D p → R) :=
  Submodule.span R (Pi.basisFun R (ReducedState D p) ''
    {x | x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o = c})

end Published3.Khovanov
