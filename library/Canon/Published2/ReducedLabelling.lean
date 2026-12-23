/-
The labellings of the circles of a resolution that span the reduced Khovanov complex.
-/
import Canon.Diagram.Circle

/-!
# Reduced labellings

A resolution of a link diagram consists of circles, and the Khovanov complex has a basis element for
every labelling of these circles by `1` and `x`.  If a point of the diagram is marked, one circle of
every resolution passes through it.  The reduced complex keeps only the labellings in which this
circle carries the unit `1`.

## Main definition

* `Published2.reducedLabellings D s p`: these labellings, for the state `s` and the marked arc `p`.
-/

namespace Published2

open Diagram

/-- The *reduced labellings* of the resolution given by the state `s` of a diagram with a marked
point on the arc `p`: every circle is labelled `1` or `x`, and the circle through the marked point
is labelled `1`.  They form a basis of the summand of the reduced Khovanov complex at the vertex `s`
of the cube of resolutions.

See more: lipshitz-sarkar-khovanov-homotopy-type p.57
See more: kronheimer-mrowka-unknot-detector p.122 ; ozsvath-szabo-branched-double-covers p.30
Convention: `false` is the label `1` and `true` the label `x`; the reduced complex is the quotient in which the marked factor `V` is replaced by `V / ⟨x⟩`. -/
def reducedLabellings (D : PD) (s : D.State) (p : D.Edge) : Set (D.Circle s → Bool) :=
  {f | f (D.circleOf s p) = false}

end Published2
