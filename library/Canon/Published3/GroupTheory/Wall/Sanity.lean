/-
Tests of the notions on walls.
-/
import Canon.Published3.GroupTheory.Wall
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Tests of walls

Both notions depend on the wall alone, not on the half-space that gives it.  Nested half-spaces
belong to walls that do not cross, so that no walls of a line cross; in the grid the walls between
columns cross those between rows. -/

namespace Published3

open Set

variable {X : Type} {U V : Set X} {x : X}

/-- Crossing does not depend on the half-space that gives the first wall. -/
theorem wallsCross_compl_left : WallsCross Uᶜ V ↔ WallsCross U V := by
  simp only [WallsCross, compl_compl]
  tauto

/-- Crossing is symmetric. -/
theorem wallsCross_comm : WallsCross U V ↔ WallsCross V U := by
  simp only [WallsCross, inter_comm]
  tauto

/-- Walls with nested half-spaces do not cross. -/
theorem not_wallsCross_of_subset (h : U ⊆ V) : ¬WallsCross U V :=
  fun ⟨_, ⟨_, hU, hV⟩, _⟩ => hV (h hU)

/-- The walls of the integers between successive integers do not cross. -/
theorem not_wallsCross_Ici (m n : ℤ) : ¬WallsCross (Ici m) (Ici n) := by
  rcases le_total n m with h | h
  · exact not_wallsCross_of_subset (Ici_subset_Ici.2 h)
  · exact fun hc => not_wallsCross_of_subset (Ici_subset_Ici.2 h) (wallsCross_comm.1 hc)

/-- In the grid, every wall between columns crosses every wall between rows. -/
theorem wallsCross_grid (m n : ℤ) :
    WallsCross {p : ℤ × ℤ | m ≤ p.1} {p : ℤ × ℤ | n ≤ p.2} :=
  ⟨⟨(m, n), by simp⟩, ⟨(m, n - 1), by simp⟩, ⟨(m - 1, n), by simp⟩, ⟨(m - 1, n - 1), by simp⟩⟩

/-- The half-space beyond a wall is one of the two half-spaces of the wall. -/
theorem farHalfSpace_eq_or : farHalfSpace U x = U ∨ farHalfSpace U x = Uᶜ := by
  by_cases h : x ∈ U
  · exact .inr (by ext; simp [farHalfSpace, h])
  · exact .inl (by ext; simp [farHalfSpace, h])

/-- The half-space beyond a wall does not contain the point from which it is seen. -/
theorem notMem_farHalfSpace : x ∉ farHalfSpace U x := not_not.2 Iff.rfl

/-- It does not depend on the half-space that gives the wall. -/
theorem farHalfSpace_compl : farHalfSpace Uᶜ x = farHalfSpace U x := by
  ext
  simp [farHalfSpace, not_iff_not]

/-- The points beyond the wall between `4` and `5`, as seen from `0`, are those from `5` on. -/
theorem farHalfSpace_Iic : farHalfSpace (Iic (4 : ℤ)) 0 = Ici 5 := by
  ext n
  simp only [farHalfSpace, mem_Iic, mem_Ici, mem_ofPred_eq]
  lia

end Published3
