import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Common

/-!
# Smoothings of straight chords in a polygon

The ends of straight chords in a polygon are linearly ordered along its boundary, starting at a
corner, and each lies on a numbered side. The boundaries between consecutive sides, joined to
the first corner, cut the polygon into triangles; the weight of a family of chords at a boundary
is the number of chords separated there. At a crossing of two chords neither of which returns to
its own side, exactly one of the two smoothings keeps all these weights and has no returning
chord; the other one has a returning chord or loses two at some boundary.

These statements are the combinatorics of leading terms of products in the skein algebra of a
punctured surface.
-/

namespace Canon.Skein.LeadTerm

variable {P : Type*} [LinearOrder P] (side : P → ℕ)

/-- The chord has its ends on two different sides. -/
def IsAcross (c : P × P) : Prop := side c.1 ≠ side c.2

/-- The weight of a chord at the boundary in front of the side `j`: one if the chord joins an
earlier side to the side `j` or a later one, and zero otherwise. -/
def chordCut (j : ℕ) (c : P × P) : ℕ :=
  if side c.1 < j ↔ side c.2 < j then 0 else 1

/-- The weight of a family of chords at the boundary in front of the side `j`. -/
def cutCount (j : ℕ) (s : List (P × P)) : ℕ := (s.map (chordCut side j)).sum

/-- The smoothing of a crossing with ends `a < b < c < d` that keeps the weights: the one with
the chord from `a` to `d`, unless `b` and `c` lie on one side. -/
def keptSmoothing (a b c d : P) : List (P × P) :=
  if side b = side c then [(a, b), (c, d)] else [(a, d), (b, c)]

/-- The smoothing of a crossing with ends `a < b < c < d` that is not kept. -/
def lostSmoothing (a b c d : P) : List (P × P) :=
  if side b = side c then [(a, d), (b, c)] else [(a, b), (c, d)]

omit [LinearOrder P] in
/-- The weight of a chord does not depend on its direction. -/
lemma chordCut_swap (j : ℕ) (c : P × P) : chordCut side j c.swap = chordCut side j c := by
  simp [chordCut, iff_comm]

variable {side}

/-- The kept smoothing keeps the weight at every boundary. -/
lemma cutCount_keptSmoothing (hside : Monotone side) {a b c d : P} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (j : ℕ) :
    cutCount side j (keptSmoothing side a b c d) = cutCount side j [(a, c), (b, d)] := by
  have := hside hab.le
  have := hside hbc.le
  have := hside hcd.le
  by_cases h : side b = side c <;> simp [keptSmoothing, cutCount, chordCut, h] <;>
    split_ifs <;> omega

/-- Neither chord of the kept smoothing returns, if neither chord of the crossing does. -/
lemma isAcross_keptSmoothing (hside : Monotone side) {a b c d : P} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hac : IsAcross side (a, c)) (hbd : IsAcross side (b, d)) :
    ∀ e ∈ keptSmoothing side a b c d, IsAcross side e := by
  have := hside hab.le
  have := hside hbc.le
  have := hside hcd.le
  simp only [IsAcross] at hac hbd ⊢
  by_cases h : side b = side c <;> simp [keptSmoothing, h] <;> omega

/-- The weight of the lost smoothing is at most that of the crossing. -/
lemma cutCount_lostSmoothing_le (hside : Monotone side) {a b c d : P} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (j : ℕ) :
    cutCount side j (lostSmoothing side a b c d) ≤ cutCount side j [(a, c), (b, d)] := by
  have := hside hab.le
  have := hside hbc.le
  have := hside hcd.le
  by_cases h : side b = side c <;> simp [lostSmoothing, cutCount, chordCut, h] <;>
    split_ifs <;> omega

/-- The lost smoothing has a returning chord or loses weight in front of the side of `c`. -/
lemma lostSmoothing_lower (hside : Monotone side) {a b c d : P} (hab : a < b) (hbc : b < c)
    (hcd : c < d) :
    (∃ e ∈ lostSmoothing side a b c d, ¬IsAcross side e) ∨
      cutCount side (side c) (lostSmoothing side a b c d) <
        cutCount side (side c) [(a, c), (b, d)] := by
  have := hside hab.le
  have := hside hbc.le
  have := hside hcd.le
  simp only [IsAcross]
  by_cases h : side b = side c
  · exact Or.inl ⟨(b, c), by simp [lostSmoothing, h], by simp [h]⟩
  · refine Or.inr ?_
    simp [lostSmoothing, cutCount, chordCut, h]
    split_ifs <;> omega

end Canon.Skein.LeadTerm
