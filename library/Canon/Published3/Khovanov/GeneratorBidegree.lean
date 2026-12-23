/-
The bigrading of the generators of the Khovanov complex.
-/
import Canon.Khovanov.QuantumGrading

/-!
# The bigrading of Khovanov generators

The Khovanov complex of an oriented link diagram is free on the enhanced states of the diagram,
the Khovanov generators.  Each of them has a homological and a quantum grading; the differential
raises the first by one and keeps the second.

## Main definitions

* `Published3.generatorBidegree o x`: the pair of the two gradings of the generator `x`.
-/

open Diagram KhovanovB

namespace Published3

/-- The **bigrading** `(gr_h, gr_q)` of a Khovanov generator `x` of an oriented link diagram with
`n₊` positive and `n₋` negative crossings.  For a generator with `r` crossings smoothed by `1`, `a`
circles labelled `v₊` and `b` circles labelled `v₋`, the homological grading is `gr_h = r - n₋` and
the quantum grading is `gr_q = a - b + r + n₊ - 2 n₋`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.10
See more: lipshitz-sarkar-steenrod-square p.4
See more: bar-natan-khovanov-2002 p.4
Convention: a diagram is a code `Diagram.PD` with an orientation; the label `false` stands for `v₊` and `true` for `v₋`. -/
def generatorBidegree {D : PD} (o : D.Orientation) (x : EnhancedState D) : ℤ × ℤ :=
  (x.homologicalDegree o, x.quantumDegree o)

end Published3
