/-
The long knot of a braid: all the strands of the braid but the first are closed, as in the
closure of the braid, and the first strand stays open. It is a morphism of the category of
framed tangles from the one-letter word to itself.

Main declaration: `TangleB.FT.longBraidClosure`.
-/
import Canon.BraidRep.Basic
import Canon.ModifiedTrace
import Canon.Tangle.FramedRibbon

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The long knot of a braid `β` on `n + 1` strands: the class of framed tangles with one open
strand that is obtained from `β` by leaving its first strand open and closing each of the other
strands, the top end of the strand joined to its bottom end by an arc on the right of the braid,
without further entanglement.

The braid is drawn in the category `FT` of framed tangles with all its strands directed
downwards: it acts on the word of `n + 1` letters `true` by the braiding of `FT`
(`BraidRep.rep`), a generator as the crossing of two neighbouring strands in which the strand
from the bottom left passes in front. The last `n` strands are then closed by the right partial
trace of the ribbon category `FT` (`ModifiedTrace.rightPartialTrace` for the twist `FT.twist`):
cups below the braid and caps above it, with the blackboard framing. The result is a morphism
from the one-letter word to itself, the open strand with the closed strands around it.

See more: garoufalidis-le-q-holonomic p.31
See more: garoufalidis-le-q-holonomic p.13
Convention: `B_m` is `Braid.BraidGroup (n + 1)`, `m = n + 1`; strands are directed downwards and numbered from the left; a generator is the positive crossing; in a product the left factor is on top; blackboard framing; if the closure of `β` is not a knot, closed components remain beside the open strand.
-/
noncomputable def longBraidClosure {n : ℕ} (β : Braid.BraidGroup (n + 1)) :
    of [true] ⟶ of [true] :=
  ModifiedTrace.rightPartialTrace twist (BraidRep.tensorPow (of [true]) n)
    (BraidRep.rep (of [true]) (n + 1) β).hom

end FT

end TangleB
