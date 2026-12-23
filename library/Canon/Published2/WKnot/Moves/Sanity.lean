/-
Tests for the moves of diagrams of long w-knots.
-/
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Published2.WKnot.Moves

/-!
# Tests for the moves of long w-knot diagrams

An example of each of the four moves, the two moves that are not imposed, and the long w-knots as
the classes of diagrams under the equivalence that the moves generate.
-/

namespace Published2.WKnot.MovesSanity

open _root_.WKnot

/-! ### The diagrams -/

/-- The diagram without crossings. -/
def line : LongGaussDiagram := ⟨[], by decide⟩

/-- A positive kink, visited first on its upper strand. -/
def kink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A positive kink, visited first on its lower strand. -/
def kinkUnder : LongGaussDiagram := ⟨[Sum.inr (0, 1), Sum.inl (0, 1)], by decide⟩

/-- One part of the knot passes twice over another, with crossings of opposite signs. -/
def bigon : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inr (0, 1), Sum.inr (1, -1)], by decide⟩

/-- One part of the knot passes twice over another, with two positive crossings. -/
def twoOver : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inr (1, 1)], by decide⟩

/-- The diagram `twoOver` with its two over passages exchanged. -/
def twoOverCrossed : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inr (0, 1)], by decide⟩

/-- Three positive crossings of a top, a middle and a bottom strand, each of which meets its two
crossings one right after the other. -/
def triangle : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1), Sum.inr (1, 1),
    Sum.inr (2, 1)], by decide⟩

/-- The diagram `triangle` after the middle strand has been moved across the crossing of the two
others. -/
def triangleMoved : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inl (2, 1), Sum.inr (1, 1), Sum.inr (2, 1),
    Sum.inr (0, 1)], by decide⟩

/-- Two positive crossings with neighbouring under passages and separated over passages. -/
def twoUnder : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (1, 1), Sum.inl (1, 1)], by decide⟩

/-- The diagram `twoUnder` with its two under passages exchanged. -/
def twoUnderCrossed : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩

/-! ### Examples of the moves -/

/-- Example. A kink may be turned over. -/
theorem isMove_kink : IsMove kink kinkUnder := by decide

/-- Example. Two crossings of opposite signs of the same two strands may be removed. -/
theorem isMove_bigon : IsMove bigon line := by decide

/-- Example. A strand may be moved across a crossing. -/
theorem isMove_triangle : IsMove triangle triangleMoved := by decide

/-- Example. Overcrossings commute. -/
theorem isMove_twoOver : IsMove twoOver twoOverCrossed := by decide

/-! ### What is no move -/

/-- Non-example. A kink may not be removed: the first Reidemeister move is not imposed. -/
theorem not_isMove_kink : ¬ IsMove kink line := by decide

/-- Non-example. Undercrossings do not commute. -/
theorem not_isMove_twoUnder : ¬ IsMove twoUnder twoUnderCrossed := by decide

/-- Non-example. Two crossings of the same sign may not be removed. -/
theorem not_isMove_twoOver : ¬ IsMove twoOver line := by decide

/-! ### The moves and long w-knots -/

/-- Property. Two diagrams show the same long w-knot exactly when a chain of moves and inverse
moves leads from one to the other. -/
theorem mk_eq_mk_iff (G G' : LongGaussDiagram) :
    LongWKnot.mk G = LongWKnot.mk G' ↔ Relation.EqvGen IsMove G G' :=
  Quot.eq

/-- Property. A move keeps the sum of the signs of the crossings. -/
theorem signSum_eq {G G' : LongGaussDiagram} (h : IsMove G G') : G.signSum = G'.signSum :=
  LongGaussDiagram.signSum_eq_of_wMove h

/-- Non-example. No chain of moves removes a kink. -/
theorem not_eqvGen_kink : ¬ Relation.EqvGen IsMove kink line := by
  intro h
  have h1 := LongGaussDiagram.signSum_eq_of_mk_eq ((mk_eq_mk_iff kink line).2 h)
  revert h1
  decide

/-- Link. The moves are those by which long w-knots are defined. -/
theorem isMove_iff_wMove (G G' : LongGaussDiagram) : IsMove G G' ↔ WMove G G' :=
  Iff.rfl

end Published2.WKnot.MovesSanity
