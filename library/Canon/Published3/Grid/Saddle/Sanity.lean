/-
Tests for the saddle moves of grid diagrams.
-/
import Canon.Published3.Grid.Saddle
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the saddle moves of grid diagrams

Two unknots merge to one, and a knot splits into two components; a saddle move can be undone by a
saddle move; it merges two components when the two columns lie on different ones and splits a
component otherwise, so that the number of components always changes by one.
-/

namespace Published3

namespace Grid

namespace SaddleSanity

open Equiv

/-! ### Examples -/

/-- Two small squares beside each other, a diagram of the unlink of two components. -/
def unlink : Grid.Diagram 4 := ⟨1, swap 0 1 * swap 2 3, by decide⟩

/-- A diagram of the unknot, obtained from `unlink` when the `X`s of the two middle columns change
places. -/
def unknot : Grid.Diagram 4 := ⟨1, swap 0 1 * swap 2 3 * swap 1 2, by decide⟩

/-- The two components of the unlink merge. -/
theorem isMerge_unlink_unknot : IsMerge unlink unknot := by decide

/-- The reverse of this move is a saddle move that splits the unknot: it is no merge move. -/
theorem not_isMerge_unknot_unlink : IsSaddle unknot unlink ∧ ¬ IsMerge unknot unlink := by decide

/-- Columns that are not adjacent do not exchange their `X`s. -/
theorem not_isSaddle_far :
    ¬ IsSaddle unlink ⟨1, swap 0 1 * swap 2 3 * swap 0 2, by decide⟩ := by decide

/-- Two adjacent columns that exchange both decorations make no saddle move. -/
theorem not_isSaddle_commutation :
    ¬ IsSaddle unlink ⟨swap 1 2, swap 0 1 * swap 2 3 * swap 1 2, by decide⟩ := by decide

/-! ### The number of components -/

variable {n : ℕ} {G G' : Grid.Diagram n}

/-- A saddle move can be undone by a saddle move. -/
theorem isSaddle_comm : IsSaddle G G' ↔ IsSaddle G' G := by
  suffices h : ∀ {G G' : Grid.Diagram n}, IsSaddle G G' → IsSaddle G' G from ⟨h, h⟩
  rintro G G' ⟨hO, i, j, hij, hj, hX⟩
  exact ⟨hO.symm, i, j, hij, hj, by rw [hX, mul_assoc, swap_mul_self, mul_one]⟩

/-- The number of components after the exchange of the `X`s of two columns: one less if the
columns lie on different components. -/
theorem card_component_of_ne {i j : Fin n} (hO : G'.O = G.O) (hX : G'.X = G.X * swap i j)
    (h : G.comp i ≠ G.comp j) :
    Fintype.card G'.Component + 1 = Fintype.card G.Component := by
  have hn : G'.next = swap i j * G.next := by
    rw [Grid.Diagram.next, Grid.Diagram.next, hO, hX, mul_inv_rev, swap_inv, mul_assoc]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have key := Perm.card_cycles_swap_mul_of_not_sameCycle G.next
    (fun h' => h ((G.comp_eq_comp_iff).2 h') : ¬ G.next.SameCycle i j)
  rwa [← hn] at key

/-- The number of components after the exchange of the `X`s of two columns: one more if the
columns are different and lie on one component. -/
theorem card_component_of_eq {i j : Fin n} (hO : G'.O = G.O) (hX : G'.X = G.X * swap i j)
    (hij : i ≠ j) (h : G.comp i = G.comp j) :
    Fintype.card G'.Component = Fintype.card G.Component + 1 := by
  have hn : G'.next = swap i j * G.next := by
    rw [Grid.Diagram.next, Grid.Diagram.next, hO, hX, mul_inv_rev, swap_inv, mul_assoc]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have key := Perm.card_cycles_swap_mul_of_sameCycle G.next ((G.comp_eq_comp_iff).1 h) hij
  rwa [← hn] at key

/-- **A saddle move merges two components or splits one**: it is a merge move in one of the two
directions, and only in one. -/
theorem isMerge_xor (h : IsSaddle G G') : Xor (IsMerge G G') (IsMerge G' G) := by
  have h' := isSaddle_comm.1 h
  obtain ⟨hO, i, j, hij, -, hX⟩ := h
  by_cases hc : G.comp i = G.comp j
  · have := card_component_of_eq hO hX hij.ne hc
    exact Or.inr ⟨⟨h', this.symm⟩, fun h1 => by have := h1.2; omega⟩
  · have := card_component_of_ne hO hX hc
    exact Or.inl ⟨⟨isSaddle_comm.1 h', this⟩, fun h1 => by have := h1.2; omega⟩

/-- A merge move exchanges the `X`s of two adjacent columns on different components. -/
theorem isMerge_iff : IsMerge G G' ↔ G'.O = G.O ∧ ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧
    G.comp i ≠ G.comp j ∧ G'.X = G.X * swap i j := by
  constructor
  · rintro ⟨⟨hO, i, j, hij, hj, hX⟩, hc⟩
    refine ⟨hO, i, j, hij, hj, fun h => ?_, hX⟩
    have := card_component_of_eq hO hX hij.ne h
    omega
  · rintro ⟨hO, i, j, hij, hj, h, hX⟩
    exact ⟨⟨hO, i, j, hij, hj, hX⟩, card_component_of_ne hO hX h⟩

/-- A knot has no merge move. -/
theorem not_isMerge_of_knot (h : Fintype.card G.Component = 1) : ¬ IsMerge G G' := by
  rintro ⟨⟨-, i, -⟩, hc⟩
  have : 0 < Fintype.card G'.Component := Fintype.card_pos_iff.2 ⟨G'.comp i⟩
  omega

end SaddleSanity

end Grid

end Published3
