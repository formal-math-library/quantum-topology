/-
Tests for the dual of a row of ends.
-/
import Canon.Published3.Tangle.DualEnds

/-!
# Tests for dual rows of ends

* The dual of one end is the end with the other direction; the dual of the empty row is empty.
* The dual of a row followed by another one is the dual of the second row followed by the dual of
  the first one.  These rules determine the dual of every row.
* The dual of two strands that run upwards, of the colours `0` and `1` from left to right, is two
  strands that run downwards, of the colours `1` and `0`.
* A row that begins and ends with the same strand, in the same direction, is not its own dual.
-/

namespace Published3.DualEndsSanity

universe u

variable {I : Type u}

/-- The empty row is its own dual. -/
theorem dualEnds_nil : dualEnds ([] : List (TangleEnd I)) = [] := rfl

/-- The dual of a strand that runs upwards is a strand that runs downwards, and conversely. -/
theorem dualEnds_singleton (i : I) :
    dualEnds [((i, true) : TangleEnd I)] = [(i, false)] ∧
      dualEnds [((i, false) : TangleEnd I)] = [(i, true)] := by
  simp [dualEnds, TangleEnd.flip]

/-- The dual of a juxtaposition is the juxtaposition of the duals in the other order. -/
theorem dualEnds_append (s t : List (TangleEnd I)) :
    dualEnds (s ++ t) = dualEnds t ++ dualEnds s := by
  simp [dualEnds]

/-- The dual of two strands that run upwards, of the colours `0` and `1` from left to right. -/
theorem dualEnds_pair :
    dualEnds [((0 : Fin 2), true), (1, true)] = [((1 : Fin 2), false), (0, false)] := by
  decide

/-- The rules for one end and for a juxtaposition determine the dual of every row. -/
theorem eq_dualEnds (d : List (TangleEnd I) → List (TangleEnd I))
    (h : ∀ i b, d [(i, b)] = [(i, !b)]) (h' : ∀ s t, d (s ++ t) = d t ++ d s) : d = dualEnds := by
  have h0 : d [] = [] := by simpa using congrArg List.length (h' [] [])
  funext s
  induction s with
  | nil => exact h0
  | cons a s ih => simpa [h a.1 a.2, ih, dualEnds, TangleEnd.flip] using h' [a] s

/-- A row that begins with a strand and ends with the same strand in the same direction is not its
own dual. -/
theorem dualEnds_ne (a : TangleEnd I) (s : List (TangleEnd I)) :
    dualEnds (a :: s ++ [a]) ≠ a :: s ++ [a] := by
  intro h
  have h0 : a.flip = a := by simpa [dualEnds] using congrArg List.head? h
  simp [TangleEnd.flip, Prod.ext_iff] at h0

end Published3.DualEndsSanity
