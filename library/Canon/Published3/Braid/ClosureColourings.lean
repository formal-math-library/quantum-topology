/-
The number of colourings of a closed braid by a quandle.
-/
import Canon.Published3.Braid.HurwitzAction
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Quandle colourings of a closed braid

When the strands of a braid are coloured by elements of a quandle at one end, the rule at the
crossings determines their colours at the other end.  The colouring closes up to one of the closed
braid when both ends carry the same colours.

## Main definitions

* `Published3.numClosureColourings X β`: the number of colourings of the closure of the braid `β` by
  the quandle `X`.
-/

namespace Published3

/-- The number of colourings of the closure of the braid `β` by the quandle `X`: of the `n`-tuples
of colours at the ends of the strands that the Hurwitz action of `β` carries to themselves.  It is
`0` when there are infinitely many.

See more: cjkls-quandle-cohomology-state p.22
Convention: the strands of the closed braid are directed from the end of the braid word to its beginning; at a crossing `x ◃ y` is the colour `y * x` that an arc of colour `y` takes under an arc of colour `x` on its way to the left of it. -/
noncomputable def numClosureColourings (X : Type*) [Quandle X] {n : ℕ} (β : Braid.BraidGroup n) :
    ℕ :=
  (Function.fixedPoints (hurwitzAction n X β)).ncard

end Published3
