import Canon.Published2.PantsDiagram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for the arcs in a pair of pants

The numbers of arcs are the only ones with the given numbers of end points that disjoint arcs can
have.
-/

namespace Published2.PantsDiagramTests

open PantsDiagram

private theorem neg_one : (-1 : Fin 3) = 2 := rfl

private theorem neg_two : (-2 : Fin 3) = 1 := rfl

/-- If the triangle inequalities hold, then half of `n i + n j - n k` arcs join `i` and `j`. -/
theorem arcCount_of_triangle {n : Fin 3 → ℕ} (h : ∀ i, n i ≤ n (i + 1) + n (i + 2)) (i : Fin 3) :
    arcCount n i (i + 1) = (n i + n (i + 1) - n (i + 2)) / 2 ∧ arcCount n i i = 0 := by
  have h0 : n 0 ≤ n 1 + n 2 := h 0
  have h1 : n 1 ≤ n 2 + n 0 := h 1
  have h2 : n 2 ≤ n 0 + n 1 := h 2
  fin_cases i <;> simp [arcCount, neg_one, neg_two] <;> (try split_ifs) <;> omega

/-- The number of arcs does not depend on the order of the two curves. -/
theorem arcCount_comm (n : Fin 3 → ℕ) (i j : Fin 3) : arcCount n i j = arcCount n j i := by
  fin_cases i <;> fin_cases j <;> simp [arcCount, neg_one, neg_two] <;> (try split_ifs) <;> omega

/-- The arcs have `n i` ends on the boundary curve `i`. -/
theorem sum_arcCount {n : Fin 3 → ℕ} (h : Even (n 0 + n 1 + n 2)) (i : Fin 3) :
    arcCount n i i + ∑ j, arcCount n i j = n i := by
  obtain ⟨m, hm⟩ := h
  fin_cases i <;> simp [arcCount, Fin.sum_univ_three, neg_one, neg_two] <;> (try split_ifs) <;>
    omega

/-- The numbers of arcs are determined by the numbers of ends, because an arc that joins a boundary
curve to itself separates the other two. -/
theorem eq_arcCount {n : Fin 3 → ℕ} {a : Fin 3 → Fin 3 → ℕ} (hs : ∀ i j, a i j = a j i)
    (hn : ∀ i, a i i + ∑ j, a i j = n i)
    (ha : ∀ i j k, j ≠ i → k ≠ i → a i i ≠ 0 → a j k = 0) (i j : Fin 3) :
    a i j = arcCount n i j := by
  have n0 := hn 0
  have n1 := hn 1
  have n2 := hn 2
  rw [Fin.sum_univ_three] at n0 n1 n2
  rw [hs 1 0] at n1
  rw [hs 2 0, hs 2 1] at n2
  have key : a 1 1 = 0 ∧ a 2 2 = 0 ∧ (a 0 0 = 0 ∨ a 1 2 = 0) ∨
      a 0 0 = 0 ∧ a 2 2 = 0 ∧ a 0 2 = 0 ∨ a 0 0 = 0 ∧ a 1 1 = 0 ∧ a 0 1 = 0 := by
    by_cases h0 : a 0 0 = 0
    · by_cases h1 : a 1 1 = 0
      · by_cases h2 : a 2 2 = 0
        · exact .inl ⟨h1, h2, .inl h0⟩
        · exact .inr (.inr ⟨h0, h1, ha 2 0 1 (by decide) (by decide) h2⟩)
      · exact .inr (.inl ⟨h0, ha 1 2 2 (by decide) (by decide) h1,
          ha 1 0 2 (by decide) (by decide) h1⟩)
    · exact .inl ⟨ha 0 1 1 (by decide) (by decide) h0, ha 0 2 2 (by decide) (by decide) h0,
        .inr (ha 0 1 2 (by decide) (by decide) h0)⟩
  have hs1 := hs 1 0
  have hs2 := hs 2 0
  have hs3 := hs 2 1
  clear hs hn ha
  fin_cases i <;> fin_cases j <;> simp [arcCount, neg_one, neg_two] <;> (try split_ifs) <;> omega

/-- The diagram with `3`, `2` and `3` ends has one arc between the first two boundary curves and two
between the first and the last. -/
theorem arcCount_triangle : arcCount ![3, 2, 3] 0 1 = 1 ∧ arcCount ![3, 2, 3] 0 2 = 2 := by
  decide

/-- The diagram with `1`, `2` and `5` ends has one arc from the last boundary curve to itself, and
two arcs between this curve and the second one. -/
theorem arcCount_self : arcCount ![1, 2, 5] 2 2 = 1 ∧ arcCount ![1, 2, 5] 2 1 = 2 := by
  decide

/-- A boundary curve with six ends has two arcs to itself, if the other two have one end each. -/
theorem arcCount_six : ∀ i, arcCount (fun j => if j = i then 6 else 1) i i = 2 := by
  decide

end Published2.PantsDiagramTests
