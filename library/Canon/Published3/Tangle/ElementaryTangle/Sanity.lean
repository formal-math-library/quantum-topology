/-
Tests for the ends of coloured tangles and for the elementary coloured tangles.
-/
import Canon.Published3.Tangle.ElementaryTangle
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Tests for elementary coloured tangles

* With `n` colours there are `2 * n` ends: every colour occurs with both directions.
* With `n` colours and `m` coupons there are `2 * n` cups, `2 * n` caps, `2 * (2 * n) ^ 2` crossings
  and the `m` coupons.  For one colour and no coupon these are the two cups, the two caps, and the
  two crossings for each choice of the directions of two strands.
* Every elementary tangle is of exactly one of the four kinds, and its strands, with their colours
  and directions, and the strand that passes over are determined by it.
-/

namespace Published3.ElementaryTangleSanity

open Diagram.Layered

universe u v

/-- Every colour gives two ends, one for each direction. -/
theorem card_tangleEnd (n : ℕ) : Nat.card (TangleEnd (Fin n)) = 2 * n := by
  simp [mul_comm]

/-- With one colour an end is a sign. -/
theorem tangleEnd_unit (e : TangleEnd Unit) : e = ((), true) ∨ e = ((), false) := by
  rcases e with ⟨⟨⟩, _ | _⟩ <;> simp

/-- The number of elementary tangles with `n` colours and `m` coupons: the coupons, the cups, the
caps, and two crossings for any two ends. -/
theorem card_elementaryTangle (n m : ℕ) :
    Nat.card (ElementaryTangle (Fin n) (Fin m)) = m + 2 * n + 2 * n + 2 * (2 * n) ^ 2 := by
  rw [Nat.card_eq_fintype_card]
  simp
  ring

variable {I : Type u} {K : Type v}

/-- An elementary tangle is a crossing, a cup, a cap or a coupon. -/
theorem elementaryTangle_cases (g : ElementaryTangle I K) :
    (∃ (a b : TangleEnd I) (over : Bool), g = Piece.cross a b over) ∨
      (∃ a : TangleEnd I, g = Piece.cup a) ∨ (∃ a : TangleEnd I, g = Piece.cap a) ∨
        ∃ k : K, g = Piece.node k := by
  rcases g with k | a | a | ⟨a, b, over⟩
  · exact .inr (.inr (.inr ⟨k, rfl⟩))
  · exact .inr (.inr (.inl ⟨a, rfl⟩))
  · exact .inr (.inl ⟨a, rfl⟩)
  · exact .inl ⟨a, b, over, rfl⟩

/-- The two crossings of the same two strands are different elementary tangles. -/
theorem cross_ne_cross (a b : TangleEnd I) :
    (Piece.cross a b true : ElementaryTangle I K) ≠ Piece.cross a b false := by
  simp [Piece.cross]

/-- A crossing determines its two strands and the one that passes over. -/
theorem cross_inj {a b a' b' : TangleEnd I} {over over' : Bool} :
    (Piece.cross a b over : ElementaryTangle I K) = Piece.cross a' b' over' ↔
      a = a' ∧ b = b' ∧ over = over' := by
  simp [Piece.cross]

/-- Cups, caps, crossings and coupons are different. -/
theorem kinds_ne (a b c : TangleEnd I) (over : Bool) (k : K) :
    (Piece.cup a : ElementaryTangle I K) ≠ Piece.cap b ∧
      (Piece.cup a : ElementaryTangle I K) ≠ Piece.cross b c over ∧
      (Piece.cap a : ElementaryTangle I K) ≠ Piece.cross b c over ∧
      (Piece.node k : ElementaryTangle I K) ≠ Piece.cup a ∧
      (Piece.node k : ElementaryTangle I K) ≠ Piece.cap a ∧
      (Piece.node k : ElementaryTangle I K) ≠ Piece.cross a b over := by
  simp [Piece.cross, Piece.cup, Piece.cap, Piece.node]

end Published3.ElementaryTangleSanity
