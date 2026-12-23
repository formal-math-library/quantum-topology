import Canon.Published3.Tangle.BraidDiagram
import Canon.Published3.Tangle.Closure

/-!
# The sliced diagram of a closed braid

The closure of a braid is drawn with nested cups below the braid, one crossing for each letter of
the word, and nested caps above it: each upper end of the braid is joined to the lower end below it
by an arc around the right side.

## Main definition

* `Published3.closedBraidDiagram`: the sliced diagram of the closure of a braid word.
-/

universe u v

namespace Published3

open Braid

variable {I : Type u} {K : Type v} {n : ℕ}

/-- The sliced diagram of the **closure of a braid word** on the row of ends `s`: nested cups, one
crossing of neighbouring strands for each letter, and nested caps, from the bottom to the top. The
colours and directions of the strands close up, since the braid permutes the row `s` to itself; this
is always so when all ends of the row are the same.

See more: birman-brendle-braids-survey p.12
See more: cdm-vassiliev-book p.30 -/
def closedBraidDiagram (bot top : K → List (TangleEnd I)) (w : List (Fin (n - 1) × Bool))
    (s : Fin n → TangleEnd I) (hs : braidEnds (BraidGroup.mk n (FreeGroup.mk w)) s = s) :
    SlicedTangle bot top [] [] :=
  ((braidDiagram bot top w s).copy rfl (congrArg List.ofFn hs)).rightClosure

end Published3
