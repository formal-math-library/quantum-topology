import Canon.Published3.Tangle.BundleCrossing

/-!
# A circle round a bundle of strands

A bundle of parallel strands is encircled by an unknotted circle, a meridian of the bundle.  In the
chain-mail link of a triangulated three-manifold such a circle goes round the strands that pass
through a triangle.

## Main definitions

* `SlicedTangle.encircling`: a bundle of strands with a circle round it.
-/

universe u v

namespace Published3.SlicedTangle

open Diagram.Layered

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The simple tangles of a circle round a bundle of strands: a minimum on the right of the bundle,
whose left arm crosses the bundle to the left and back again, and a maximum. -/
def encirclingWord (over : Bool) (s : List (TangleEnd I)) (i : I) : List (SimpleTangle I K) :=
  (s, .cup (i, true), []) ::
    ((crossingWord over s [(i, true)] ++ crossingWord over [(i, true)] s).map
      (Layer.whisker [] [(i, false)]) ++ [(s, .cap (i, false), [])])

theorem isPath_encirclingWord (over : Bool) (s : List (TangleEnd I)) (i : I) :
    IsPath TangleEnd.flip bot top s (encirclingWord over s i) s := by
  have h := isPath_whisker [] [(i, false)]
    (isPath_append (isPath_crossingWord (bot := bot) (top := top) over s [(i, true)])
      (isPath_crossingWord over [(i, true)] s))
  refine ⟨by simp [Layer.dom, Piece.dom, Piece.cup],
    isPath_append (t := s ++ [(i, true), (i, false)]) ?_ ⟨?_, ?_⟩⟩
  · simpa [Layer.cod, Piece.cod, Piece.cup, TangleEnd.flip] using h
  · simp [Layer.dom, Piece.dom, Piece.cap, TangleEnd.flip]
  · simp [Layer.cod, Piece.cod, Piece.cap, IsPath]

/-- The bundle of parallel strands with the ends `s`, **encircled** by an unknotted circle of the
colour `i`, a meridian of the bundle.  The linking number of the circle with an upward strand of the
bundle is `1` if `over` is true, and `-1` otherwise.

See more: barenz-barrett-dichromatic-state-sum p.16
See more: bcgp-non-semisimple-tqft p.58
See more: bcgp-non-semisimple-tqft p.60
See more: standard textbooks -/
def encircling (over : Bool) (s : List (TangleEnd I)) (i : I) : SlicedTangle bot top s s :=
  ⟨encirclingWord over s i, isPath_encirclingWord over s i⟩

end Published3.SlicedTangle
