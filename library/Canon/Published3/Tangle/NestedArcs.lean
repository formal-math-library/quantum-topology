/-
Nested cups and nested caps of a row of ends of a coloured tangle.
-/
import Canon.Published3.Tangle.DualEnds
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Nested cups and caps

Nested cups lead from the empty row to a row of ends followed by its dual, and nested caps lead from
the dual row followed by the row to the empty row.  They are the duality morphisms of the category
of coloured tangles.

## Main definitions

* `SlicedTangle.nestedCups`: the nested cups of a row of ends.
* `SlicedTangle.nestedCaps`: the nested caps of a row of ends.
-/

universe u v

namespace Published3

open Diagram.Layered

variable {I : Type u} {K : Type v}

/-- The dual of a row is the dual of its remainder followed by its first end, reversed. -/
theorem dualEnds_cons (a : TangleEnd I) (s : List (TangleEnd I)) :
    dualEnds (a :: s) = dualEnds s ++ [a.flip] := by
  simp [dualEnds]

namespace SlicedTangle

variable {bot top : K → List (TangleEnd I)}

/-- The same sliced diagram, when its two rows of ends are written in another way. -/
def copy {s t s' t' : List (TangleEnd I)} (T : SlicedTangle bot top s t) (hs : s = s')
    (ht : t = t') : SlicedTangle bot top s' t' :=
  ⟨T.1, hs ▸ ht ▸ T.2⟩

/-- The simple tangles of the nested cups of a row, from the outermost cup to the innermost one. -/
def cupsWord : List (TangleEnd I) → List (SimpleTangle I K)
  | [] => []
  | a :: s => ([], .cup a, []) :: (cupsWord s).map (Layer.whisker [a] [a.flip])

/-- The simple tangles of the nested caps of a row, from the innermost cap to the outermost one. -/
def capsWord : List (TangleEnd I) → List (SimpleTangle I K)
  | [] => []
  | a :: s => (dualEnds s, .cap a, s) :: capsWord s

theorem isPath_cupsWord (s : List (TangleEnd I)) :
    IsPath TangleEnd.flip bot top [] (cupsWord s) (s ++ dualEnds s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    refine ⟨rfl, ?_⟩
    simpa [dualEnds_cons, Layer.cod, Piece.cod, Piece.cup] using isPath_whisker [a] [a.flip] ih

theorem isPath_capsWord (s : List (TangleEnd I)) :
    IsPath TangleEnd.flip bot top (dualEnds s ++ s) (capsWord s) [] := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    exact ⟨by simp [dualEnds_cons, Layer.dom, Piece.dom, Piece.cap],
      by simpa [Layer.cod, Piece.cod, Piece.cap] using ih⟩

/-- The nested cups of the row `s`: each end of `s` is joined by a cup to the corresponding end of
the dual row, which stands on the right of `s`.  The cup of the first end of `s` is the outermost
one.  This is the coevaluation of `s` in the category of coloured tangles.

See more: habiro-bottom-tangles p.16
Convention: the value is a sliced diagram of the tangle, which the source takes up to isotopy; ends carry colours, which the source does not have; diagrams are read from the bottom to the top, those of the source from the top to the bottom. -/
def nestedCups (s : List (TangleEnd I)) : SlicedTangle bot top [] (s ++ dualEnds s) :=
  ⟨cupsWord s, isPath_cupsWord s⟩

/-- The nested caps of the row `s`: each end of `s` is joined by a cap to the corresponding end of
the dual row, which stands on the left of `s`.  The cap of the first end of `s` is the innermost
one.  This is the evaluation of `s` in the category of coloured tangles.

See more: habiro-bottom-tangles p.16
Convention: the value is a sliced diagram of the tangle, which the source takes up to isotopy; ends carry colours, which the source does not have; diagrams are read from the bottom to the top, those of the source from the top to the bottom. -/
def nestedCaps (s : List (TangleEnd I)) : SlicedTangle bot top (dualEnds s ++ s) [] :=
  ⟨capsWord s, isPath_capsWord s⟩

end SlicedTangle

end Published3
