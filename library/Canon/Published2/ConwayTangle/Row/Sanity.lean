/-
Tests for rows of tangle diagrams.
-/
import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.ClosedRowCycle
import Canon.Published2.ConwayTangle.Row

/-!
# Tests for rows of tangle diagrams

The sum of a list of tangle diagrams is computed for short lists and for the concatenation of two
lists.  Some crossings in a row form a horizontal band, and the numerator closures of the rows of
rational tangles are the diagrams `Diagram.closedRow`.
-/

namespace Published2.ConwayTangle.RowSanity

open Diagram

/-- The sum of no diagrams is the tangle `0`. -/
theorem row_nil : row [] = zeroTangle := rfl

/-- The sum of a single diagram is this diagram. -/
theorem row_singleton (T : TangleB.PD 2 2) : row [T] = T := tangleSum_rightUnit T

/-- The sum of two diagrams. -/
theorem row_pair (S T : TangleB.PD 2 2) : row [S, T] = tangleSum S T :=
  congrArg (tangleSum S) (row_singleton T)

/-- Two rows placed side by side form a row. -/
theorem row_append (l m : List (TangleB.PD 2 2)) : row (l ++ m) = tangleSum (row l) (row m) := by
  rw [row, List.foldr_append, foldr_tangleSum_eq]
  rfl

/-- The crossings of a row are those of its diagrams. -/
theorem numCrossings_row (l : List (TangleB.PD 2 2)) :
    (row l).numCrossings = (l.map TangleB.PD.numCrossings).sum := by
  induction l with
  | nil => rfl
  | cons T l ih => exact congrArg (T.numCrossings + ·) ih

/-- A row of crossings is a horizontal band of crossings. -/
theorem row_replicate (n : ℕ) : row (List.replicate n (rationalTangle [1])) = rationalTangle [n] := by
  have h : ∀ m : ℕ, rationalTangle [(m : ℤ)] = (hTwist true)^[m] zeroTangle := fun m => by
    cases m with
    | zero => rfl
    | succ m =>
      have hp : decide (0 < ((m + 1 : ℕ) : ℤ)) = true := by simp
      show (hTwist (decide (0 < ((m + 1 : ℕ) : ℤ))))^[((m + 1 : ℕ) : ℤ).natAbs] zeroTangle = _
      rw [hp, Int.natAbs_natCast]
  rw [h]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', row_append, ih, Function.iterate_succ_apply', row_singleton]
    show tangleSum _ (hTwist true zeroTangle) = _
    rw [← hTwist_tangleSum, tangleSum_rightUnit]

/-- The first diagram of a row is the leftmost one: in the row of a vertical band of two crossings
and a single crossing, the end NW lies at the upper crossing of the band, the end NE at the single
crossing. -/
theorem row_order :
    (row [rationalTangle [0, 2], rationalTangle [1]]).edge (Sum.inr endNW) =
      Sum.inl (⟨1, by decide⟩, 0) ∧
    (row [rationalTangle [0, 2], rationalTangle [1]]).edge (Sum.inr endNE) =
      Sum.inl (⟨2, by decide⟩, 3) := by decide

/-- The numerator closure of a row of rational tangles is the closed row of their continued
fractions. -/
theorem numerator_row (a : List (List ℤ)) : numerator (row (a.map rationalTangle)) = closedRow a :=
  rfl

end Published2.ConwayTangle.RowSanity
