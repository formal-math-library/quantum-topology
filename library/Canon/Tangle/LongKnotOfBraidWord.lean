/-
The long knot of a braid word: the long knot of the braid that the word represents, in which all
the strands but the first are closed.

Main declaration: `TangleB.FT.longKnotOfBraidWord`.
-/
import Canon.Tangle.LongBraidClosure

namespace TangleB

namespace FT

/-- The long knot `K'` of a word `w` in the generators `σ 0, …, σ (n - 1)` of the braid group on
`n + 1` strands and their inverses: the long knot `TangleB.FT.longBraidClosure` of the braid
that `w` represents, obtained from that braid by leaving its first strand open and closing each
of the other strands as in the closure of the braid. The word is the list of its letters: the
letter `(i, true)` is the generator `σ i` and the letter `(i, false)` is its inverse, and the
braid of the word is `Braid.BraidGroup.mk`, the product of the letters in their order.

See more: garoufalidis-le-q-holonomic p.13
See more: garoufalidis-le-q-holonomic p.31
Convention: `m = n + 1` strands; the letter `(i, true)` is the source's σ_{i+1} and `(i, false)` its inverse, the flag being the exponent; the result is a class of framed tangles, with the blackboard framing; if the closure of the braid is not a knot, closed components remain beside the open strand.
-/
noncomputable def longKnotOfBraidWord {n : ℕ} (w : List (Fin n × Bool)) : of [true] ⟶ of [true] :=
  longBraidClosure (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))

end FT

end TangleB
