import Canon.Khovanov.Basic

/-!
# The degree of an enhanced state

The enhanced states of a link diagram form the basis of the Khovanov bracket, the complex before the
shifts by the numbers of positive and negative crossings, and every one of them has a degree in it.

## Main definitions

* `Published2.bracketDegree x`: the degree of the enhanced state `x`.
-/

namespace Published2

open KhovanovB

/-- The **degree** of an enhanced state in the Khovanov bracket: the number of its circles labelled
`v₊`, minus the number of its circles labelled `v₋`, plus the number of the crossings that carry the
1-smoothing.

See more: bar-natan-khovanov-2002 p.4
Convention: without the final shift by the numbers of positive and negative crossings of an oriented diagram. -/
def bracketDegree {D : Diagram.PD} (x : EnhancedState D) : ℤ :=
  x.qDegree

end Published2
