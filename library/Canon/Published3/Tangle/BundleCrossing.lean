/-
The crossing of two bundles of parallel strands.
-/
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# The crossing of two bundles of strands

Two bundles of parallel strands exchange their places, the first one passing over the second one or
under it.  The positive crossing, in which the first bundle is over, is the braiding of the category
of coloured tangles.

## Main definitions

* `SlicedTangle.bundleCrossing`: the crossing of two bundles of parallel strands.
-/

universe u v

namespace Published3.SlicedTangle

open Diagram.Layered

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The simple tangles of the crossing of two bundles: the strands of the first bundle, beginning
with the last one, cross all strands of the second bundle one after the other. -/
def crossingWord (over : Bool) : List (TangleEnd I) → List (TangleEnd I) → List (SimpleTangle I K)
  | [], _ => []
  | a :: s, t => (crossingWord over s t).map (Layer.whisker [a] []) ++
      (Layer.pass a over [] t).map (Layer.whisker [] s)

/-- A strand that crosses the strands `s` one after the other leads to their right side. -/
theorem isPath_pass (a : TangleEnd I) (over : Bool) (p s : List (TangleEnd I)) :
    IsPath TangleEnd.flip bot top (p ++ a :: s) (Layer.pass a over p s) (p ++ s ++ [a]) := by
  induction s generalizing p with
  | nil => exact congrArg (· ++ [a]) (List.append_nil p).symm
  | cons b s ih =>
    refine ⟨by simp [Layer.dom, Piece.dom, Piece.cross], ?_⟩
    simpa [Layer.cod, Piece.cod, Piece.cross] using ih (p ++ [b])

theorem isPath_crossingWord (over : Bool) (s t : List (TangleEnd I)) :
    IsPath TangleEnd.flip bot top (s ++ t) (crossingWord over s t) (t ++ s) := by
  induction s with
  | nil => exact (List.append_nil t).symm
  | cons a s ih =>
    have h1 := isPath_whisker [a] [] ih
    have h2 := isPath_whisker [] s (isPath_pass (bot := bot) (top := top) a over [] t)
    simp only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] at h1 h2
    exact isPath_append h1 h2

/-- The crossing of the bundle of parallel strands with the ends `s` and the bundle with the ends
`t`: the two bundles exchange their places, and every strand of `s` crosses every strand of `t`
once. The bundle `s` passes over the bundle `t` if `over` is true, and under it otherwise. With `s`
over `t` this is the braiding of `s` and `t` in the category of coloured tangles.

See more: habiro-bottom-tangles p.16 -/
def bundleCrossing (over : Bool) (s t : List (TangleEnd I)) :
    SlicedTangle bot top (s ++ t) (t ++ s) :=
  ⟨crossingWord over s t, isPath_crossingWord over s t⟩

end Published3.SlicedTangle
