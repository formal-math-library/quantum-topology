/-
Tests for the crossings of a grid diagram.
-/
import Canon.Published3.Grid.Crossing
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Tests for the crossings of a grid diagram

* A column and a row cross exactly when the open segments between their decorations meet in the
  plane, and then they meet in the centre of their common square.
* The `5 × 5` diagram of the trefoil has three crossings, the `4 × 4` diagram of the Hopf link has
  two, and the `2 × 2` diagram of the unknot has none.
* A column does not cross the rows of its decorations, and the crossings do not depend on the
  orientation of the link.
-/

namespace Published3.Grid.CrossingSanity

open Equiv Set

section Plane

variable {n : ℕ} (G : Grid.Diagram n) (i j : Fin n)

/-- The centre of the square in the column `i` and the row `j`. -/
noncomputable def centre (i j : Fin n) : ℝ × ℝ :=
  ((i : ℕ) + 1 / 2, (j : ℕ) + 1 / 2)

/-- The centre of a square lies between the centres of two others on the same line exactly when its
number lies between theirs. -/
theorem mem_openSegment_iff {a b c : Fin n} (h : b ≠ c) :
    ((a : ℕ) + 1 / 2 : ℝ) ∈ openSegment ℝ ((b : ℕ) + 1 / 2 : ℝ) ((c : ℕ) + 1 / 2) ↔
      a ∈ uIoo b c := by
  rcases h.lt_or_gt with h | h
  · rw [openSegment_eq_Ioo (by simpa using h), uIoo_of_lt h]
    simp
  · rw [openSegment_symm, openSegment_eq_Ioo (by simpa using h), uIoo_of_gt h]
    simp

/-- The open segments between the decorations of a column and of a row meet at most in the centre of
their common square, and they do so exactly when the column and the row cross. -/
theorem openSegment_inter_openSegment :
    openSegment ℝ (centre i (G.O i)) (centre i (G.X i)) ∩
      openSegment ℝ (centre (G.O.symm j) j) (centre (G.X.symm j) j) =
        {p | p = centre i j ∧ IsCrossing G i j} := by
  have h : G.O.symm j ≠ G.X.symm j := fun h => G.O_ne_X (G.O.symm j) (by
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply])
  simp only [centre, ← Prod.image_mk_openSegment_left, ← Prod.image_mk_openSegment_right]
  ext p
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ⟨x, hx, hxy⟩⟩
    obtain ⟨hx', hy'⟩ := Prod.ext_iff.1 hxy
    dsimp only at hx' hy'
    subst hx' hy'
    exact ⟨rfl, (mem_openSegment_iff (G.O_ne_X i)).1 hy, (mem_openSegment_iff h).1 hx⟩
  · rintro ⟨rfl, hj, hi⟩
    exact ⟨⟨_, (mem_openSegment_iff (G.O_ne_X i)).2 hj, rfl⟩,
      ⟨_, (mem_openSegment_iff h).2 hi, rfl⟩⟩

/-- A column and a row cross exactly when the open segments between their decorations meet. -/
theorem isCrossing_iff_nonempty : IsCrossing G i j ↔
    (openSegment ℝ (centre i (G.O i)) (centre i (G.X i)) ∩
      openSegment ℝ (centre (G.O.symm j) j) (centre (G.X.symm j) j)).Nonempty := by
  rw [openSegment_inter_openSegment]
  exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- A column does not cross the rows of its two decorations: there the link turns. -/
theorem not_isCrossing_O : ¬ IsCrossing G i (G.O i) ∧ ¬ IsCrossing G i (G.X i) := by
  simp [IsCrossing]

/-- The crossings do not depend on the orientation of the link, which exchanges the two kinds of
decorations. -/
theorem isCrossing_reverse :
    IsCrossing ⟨G.X, G.O, fun k => (G.O_ne_X k).symm⟩ i j ↔ IsCrossing G i j := by
  simp [IsCrossing, uIoo_comm]

end Plane

/-- The crossings of the `5 × 5` diagram of the trefoil with the `O`s on the diagonal and each `X`
two rows higher. -/
theorem crossings_trefoil :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
      IsCrossing ⟨1, finRotate 5 ^ 2, by decide⟩ p.1 p.2) = {(1, 2), (2, 3), (3, 1)} := by
  decide

/-- The crossings of the `4 × 4` diagram of the Hopf link. -/
theorem crossings_hopf :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      IsCrossing ⟨1, finRotate 4 ^ 2, by decide⟩ p.1 p.2) = {(1, 2), (2, 1)} := by
  decide

/-- The `2 × 2` diagram of the unknot has no crossing. -/
theorem not_isCrossing_unknot (i j : Fin 2) :
    ¬ IsCrossing ⟨1, swap 0 1, by decide⟩ i j := by
  revert i j
  decide

end Published3.Grid.CrossingSanity
