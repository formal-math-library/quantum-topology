/-
Tests for crossing changes of braid words.
-/
import Canon.Published2.Braid.CrossingChange
import Canon.Published2.Braid.Strands.Sanity
import Canon.Lemmas.Braid.ClosureDiagram.Skein

/-!
# Tests for crossing changes of braid words

The closures of two words that differ by a crossing change have diagrams that differ by a change of
one crossing. The words have the same permutation, and their exponent sums differ by two. The
relation is symmetric, but a word is not related to itself. Changing a crossing of the word of a
full twist of two strands leads to a word of the trivial braid.
-/

namespace Published2.Braid.CrossingChangeSanity

open _root_.Braid Diagram

variable {n : ℕ} {v w : List (Fin (n - 1) × Bool)}

/-- The diagrams of the closures differ by the change of one crossing. -/
theorem exists_crossingChange_closureDiagram (h : IsCrossingChange v w) :
    ∃ c, PD.Iso ((closureDiagram v).crossingChange c) (closureDiagram w) := by
  obtain ⟨u, u', i, b, rfl, rfl⟩ := h
  exact ⟨midLetter u (i, b) u', (isoCarrying_crossingChange_mid u u' i b).iso⟩

/-- A crossing change can be undone by a crossing change. -/
theorem isCrossingChange_symm (h : IsCrossingChange v w) : IsCrossingChange w v := by
  obtain ⟨u, u', i, b, rfl, rfl⟩ := h
  exact ⟨u, u', i, !b, rfl, by rw [Bool.not_not]⟩

/-- A crossing change does not change the permutation of the braid. -/
theorem toPerm_eq (h : IsCrossingChange v w) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk v)) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) := by
  obtain ⟨u, u', i, b, rfl, rfl⟩ := h
  have h1 : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [(i, b)])) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [(i, !b)])) := by
    cases b
    exacts [Equiv.swap_inv _ _, (Equiv.swap_inv _ _).symm]
  rw [← List.singleton_append, ← List.singleton_append (x := (i, !b))]
  simp only [← FreeGroup.mul_mk, map_mul, h1]

/-- A crossing change changes the exponent sum by two. -/
theorem natAbs_exponentSum_sub (h : IsCrossingChange v w) :
    ((BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk v))).toAdd -
      (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))).toAdd).natAbs = 2 := by
  obtain ⟨u, u', i, b, rfl, rfl⟩ := h
  rw [StrandsSanity.toAdd_exponentSum, StrandsSanity.toAdd_exponentSum]
  cases b <;> simp

/-- The change of one of the two crossings of a full twist of two strands. -/
theorem isCrossingChange_full_twist :
    IsCrossingChange [((0 : Fin (2 - 1)), true), (0, true)] [(0, true), (0, false)] :=
  ⟨[(0, true)], [], 0, true, rfl, rfl⟩

/-- No word differs from itself by a crossing change. -/
theorem not_isCrossingChange_self : ¬ IsCrossingChange w w := fun h => by
  simpa using natAbs_exponentSum_sub h

/-- Words that differ in two signs do not differ by a crossing change. -/
theorem not_isCrossingChange_two :
    ¬ IsCrossingChange [((0 : Fin (2 - 1)), true), (0, true)] [(0, false), (0, false)] :=
    fun h => by
  have h1 := natAbs_exponentSum_sub h
  rw [StrandsSanity.toAdd_exponentSum, StrandsSanity.toAdd_exponentSum] at h1
  exact absurd h1 (by decide)

end Published2.Braid.CrossingChangeSanity
