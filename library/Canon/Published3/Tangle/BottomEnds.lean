/-
The row of ends of a bottom tangle.
-/
import Canon.Published3.Tangle.ElementaryTangle

/-!
# The ends of a bottom tangle

The components of a bottom tangle are arcs, and the two ends of each of them stand side by side on
one horizontal line, in the order of the components.

## Main definitions

* `Published3.bottomEnds`: the row of ends of a bottom tangle.
-/

universe u

namespace Published3

/-- The row of ends of a bottom tangle whose components have the colours `c`, from left to right:
for every component a strand that runs downwards and next to it, on the right, a strand of the same
colour that runs upwards.  For `n` components of one colour this is the object `b ^ ⊗ n` of the
category of tangles, where `b` is `↓ ⊗ ↑`.

See more: habiro-bottom-tangles p.16
Convention: the components are coloured; the strands of the source have no colours. -/
def bottomEnds {I : Type u} (c : List I) : List (TangleEnd I) :=
  c.flatMap fun i => [(i, false), (i, true)]

end Published3
