/-
The linking matrix of a sliced link diagram.
-/
import Canon.Published3.Tangle.Writhe
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The linking matrix of a sliced link diagram

The diagram of an oriented link, with the framing of the plane, determines the linking numbers of
its components and their framings.  Both are signed numbers of crossings, and they are the entries
of the linking matrix.  In a sliced diagram the components are told apart by their colours.

## Main definition

* `SlicedTangle.linkingMatrix`: the linking matrix of a sliced diagram without ends.
-/

universe u v

namespace Published3

variable {I : Type u} {K : Type v} [DecidableEq I]

/-- What an elementary tangle adds to the linking number of the components with the colours `i` and
`j`: its sign when it is a crossing at which `i` passes over `j`, and `0` otherwise. -/
def ElementaryTangle.linkingSign (i j : I) (g : ElementaryTangle I K) : ℤ :=
  match g with
  | .inr (.inr (.inr (a, b, over))) =>
    if (if over then a.1 else b.1) = i ∧ (if over then b.1 else a.1) = j then sign g else 0
  | _ => 0

namespace SlicedTangle

variable {bot top : K → List (TangleEnd I)}

/-- The **linking matrix** of an oriented link with the framing of the plane, read off a sliced
diagram whose colours are the names of the components.  The entry of two components `i` and `j` is
their linking number, the sum of the signs of the crossings at which `i` passes over `j`.  The
diagonal entry of `i` is its framing, the sum of the signs of the crossings of `i` with itself.

See more: beke-hayden-tour-dimension-four p.7
Convention: the crossings at which `i` passes over `j` are counted, which gives the same number as half of all signed crossings of `i` and `j`; each colour is the name of one component. -/
def linkingMatrix (T : SlicedTangle bot top [] []) : Matrix I I ℤ :=
  .of fun i j => (T.1.map fun l => ElementaryTangle.linkingSign i j l.2.1).sum

end SlicedTangle

end Published3
