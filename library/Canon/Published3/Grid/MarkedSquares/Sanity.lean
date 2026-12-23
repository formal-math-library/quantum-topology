/-
Tests for the marked squares of a grid diagram and the rectangles that avoid them.
-/
import Canon.Grid.Homology
import Canon.Published3.Grid.MarkedSquares
import Canon.Published3.Grid.Multiplicity
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `Published3.Grid.markedSquares` and `Published3.Grid.Avoids`

The diagram of the trefoil of grid number five, the numbers of marked squares in the rows and the
columns, and the differential that counts the rectangles without decorations.
-/

namespace Published3.Grid.MarkedSquaresSanity

open Equiv

variable {n : ℕ}

/-- The marked squares of the diagram of the trefoil with the `O` of each column `i` in the row
`i + 1` and its `X` in the row `i + 3`, modulo five. -/
theorem markedSquares_trefoil :
    markedSquares ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩ =
      {(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 3), (1, 4), (2, 0), (3, 1), (4, 2)} := by
  decide

/-- A grid diagram of grid number `n` has `2 n` marked squares, since no square carries both
decorations. -/
theorem card_markedSquares (G : Grid.Diagram n) : (markedSquares G).card = 2 * n := by
  have h : markedSquares G = (Finset.univ.image fun i => (i, G.O i)) ∪
      Finset.univ.image fun i => (i, G.X i) := by
    ext ⟨i, j⟩
    simp [markedSquares, eq_comm]
  have hi : ∀ f : Fin n → Fin n, Function.Injective fun i => (i, f i) := fun f i j hij =>
    (Prod.ext_iff.1 hij).1
  rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (hi _),
    Finset.card_image_of_injective _ (hi _), Finset.card_univ, Fintype.card_fin, two_mul]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  rintro _ ⟨i, rfl⟩ j hj
  obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 hj
  exact G.O_ne_X _ h'.symm

/-- In the diagram of the trefoil the square in column `0` and row `0` is a rectangle that avoids
the marked squares, and so is the square in column `1` and row `0`; together with the square in
column `2` and row `0`, which carries an `X`, they form a rectangle that does not avoid them. -/
theorem avoids_trefoil :
    Avoids ⟨0, 1, 0, 1, by decide, by decide⟩
        (markedSquares ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩) ∧
      Avoids ⟨0, 2, 0, 1, by decide, by decide⟩
        (markedSquares ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩) ∧
      ¬ Avoids ⟨0, 3, 0, 1, by decide, by decide⟩
        (markedSquares ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩) := by
  decide

/-- A rectangle that crosses the edges of the fundamental square avoids the squares in its middle
and not those in the corners. -/
theorem avoids_across :
    Avoids (n := 3) ⟨2, 1, 2, 1, by decide, by decide⟩ {(1, 1), (1, 0), (0, 1), (2, 1), (1, 2)} ∧
      ¬ Avoids (n := 3) ⟨2, 1, 2, 1, by decide, by decide⟩ {(1, 1), (0, 0)} ∧
      ¬ Avoids (n := 3) ⟨2, 1, 2, 1, by decide, by decide⟩ {(1, 1), (2, 0)} := by
  decide

/-- A rectangle avoids the marked squares exactly when every `O` and every `X` has multiplicity zero
in it. -/
theorem avoids_markedSquares_iff (G : Grid.Diagram n) (r : Grid.RectB n) :
    Avoids r (markedSquares G) ↔
      ∀ i, oMultiplicity G r.chain i = 0 ∧ xMultiplicity G r.chain i = 0 := by
  constructor
  · intro h i
    exact ⟨h _ (by simp [markedSquares]), h _ (by simp [markedSquares])⟩
  · rintro h ⟨i, j⟩ hs
    obtain rfl | rfl : j = G.O i ∨ j = G.X i := (Finset.mem_filter.1 hs).2
    · exact (h i).1
    · exact (h i).2

/-- No rectangle avoids all the squares. -/
theorem not_avoids_univ (r : Grid.RectB n) : ¬ Avoids r Finset.univ := by
  intro h
  have hl : ∀ {a b : Fin n}, a ≠ b → Grid.InArc a b a := fun {a b} hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · exact Or.inl ⟨le_rfl, h⟩
    · exact Or.inr ⟨h, Or.inl le_rfl⟩
  have := h (r.left, r.bottom) (Finset.mem_univ _)
  rw [Grid.RectB.chain, if_pos ⟨hl r.left_ne_right, hl r.bottom_ne_top⟩] at this
  exact one_ne_zero this

/-- The differential of the associated graded complex with all variables set to zero sends a grid
state to the signed sum of the final states of the empty rectangles that start at it and avoid the
marked squares. -/
theorem blockedBoundary_univ_single (G : Grid.Diagram n) (k : Type*) [CommRing k]
    (S : Grid.EmptyRectB n → ℤˣ) (x : Perm (Fin n)) :
    G.blockedBoundary k S Finset.univ (Finsupp.single (x, 0) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : Grid.EmptyRectB n =>
        r.src = x ∧ Avoids r.rect (markedSquares G)), Finsupp.single (r.tgt, 0) ((S r : ℤ) : k) := by
  rw [Grid.Diagram.blockedBoundary, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun r hr => ?_
  · rw [avoids_markedSquares_iff]
    simp only [oMultiplicity, xMultiplicity, forall_and, Finset.mem_univ, true_implies]
    tauto
  · have h := (avoids_markedSquares_iff G r.rect).1 (Finset.mem_filter.1 hr).2.2
    have h0 : G.rectExponent r.rect = 0 := funext fun i => by
      have := (h i).1
      simp only [oMultiplicity] at this
      simp [Grid.Diagram.rectExponent, this]
    rw [h0, add_zero]

end Published3.Grid.MarkedSquaresSanity
