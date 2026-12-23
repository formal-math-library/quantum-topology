import Canon.Braid.Perm
import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.Perm
import Canon.Published3.Braid.Shift
import Canon.Published3.Braid.ShiftWord
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Tests for braid words on more strands

A shifted word is written out. Words for the same braid have shifts for the same braid. One strand
added at the end gives the library's inclusion of the braid group on `n` strands in that on `n + 1`
strands. The shifted strands are permuted as by the word and the others stay, and two words that are
shifted to disjoint blocks of strands commute.
-/

namespace Published3.ShiftWordSanity

open _root_.Braid

/-- The braid of a word is the product of its letters. -/
private theorem mk_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk w) =
      (w.map fun a => cond a.2 (BraidGroup.σ a.1) (BraidGroup.σ a.1)⁻¹).prod := by
  rw [BraidGroup.mk_eq_lift, FreeGroup.lift_mk]

/-- The word `σ 0 σ 1⁻¹` on three strands, read on the last three of five strands. -/
theorem three_five :
    shiftWord (m := 3) (n := 5) 2 (by decide) [(0, true), (1, false)] = [(2, true), (3, false)] :=
  rfl

/-- With no strand in front and one behind, the braid of a word goes to its image in the braid group
on one more strand. -/
theorem inclSucc_mk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (n + 1) (FreeGroup.mk (shiftWord 0 (by omega) w)) =
      BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [BraidGroup.inclSucc, BraidGroup.lift_mk, FreeGroup.lift_mk, mk_mk, shiftWord, List.map_map]
  simp only [Function.comp_def, Nat.zero_add]

/-- The braid of a shifted word is the shifted braid. -/
theorem mk_shiftWord (m n k : ℕ) (h : k + m ≤ n) (w : Braid.Word m) :
    BraidGroup.mk n (FreeGroup.mk (shiftWord k h w)) =
      Published3.Braid.shift k h (BraidGroup.mk m (FreeGroup.mk w)) := by
  rw [Published3.Braid.shift, BraidGroup.shiftHom, BraidGroup.lift_mk, FreeGroup.lift_mk, mk_mk,
    shiftWord, List.map_map]
  rfl

/-- Shifted words for the same braid represent the same braid. -/
theorem mk_shiftWord_eq (m n k : ℕ) (h : k + m ≤ n) (u v : Braid.Word m)
    (huv : BraidGroup.mk m (FreeGroup.mk u) = BraidGroup.mk m (FreeGroup.mk v)) :
    BraidGroup.mk n (FreeGroup.mk (shiftWord k h u)) =
      BraidGroup.mk n (FreeGroup.mk (shiftWord k h v)) := by
  rw [mk_shiftWord, mk_shiftWord, huv]

/-- The permutation of a letter, whatever its sign. -/
private theorem toPerm_letter (n : ℕ) (a : Fin (n - 1) × Bool) :
    BraidGroup.toPerm n (cond a.2 (BraidGroup.σ a.1) (BraidGroup.σ a.1)⁻¹) =
      BraidGroup.adjSwap n a.1 := by
  obtain ⟨i, _ | _⟩ := a
  · exact BraidGroup.toPerm_σ_inv i
  · exact BraidGroup.toPerm_σ i

/-- The strands of the block are permuted as by the word. -/
theorem toPerm_shiftWord (m n k : ℕ) (h : k + m ≤ n) (w : List (Fin (m - 1) × Bool)) (i : Fin m) :
    (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (shiftWord k h w)))
      ⟨k + i.val, by omega⟩).val =
      k + (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk w)) i).val := by
  rw [mk_mk, mk_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [shiftWord, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, toPerm_letter, toPerm_letter]
    rw [shiftWord] at ih
    simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff, ih]
    split_ifs <;> simp only [ih] <;> omega

/-- The strands outside the block stay. -/
theorem toPerm_shiftWord_of_notMem (m n k : ℕ) (h : k + m ≤ n) (w : List (Fin (m - 1) × Bool))
    (j : Fin n) (hj : j.val < k ∨ k + m ≤ j.val) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (shiftWord k h w))) j = j := by
  rw [mk_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [shiftWord, List.map_cons, List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply,
      toPerm_letter]
    rw [shiftWord] at ih
    rw [ih, BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne] <;> simp only [ne_eq, Fin.ext_iff] <;>
      omega

/-- Words on two disjoint blocks of strands commute. -/
theorem shiftWord_comm (m m' : ℕ) (u : List (Fin (m - 1) × Bool)) (v : List (Fin (m' - 1) × Bool)) :
    BraidGroup.mk (m + m') (FreeGroup.mk (shiftWord 0 (by omega) u ++ shiftWord m le_rfl v)) =
      BraidGroup.mk (m + m') (FreeGroup.mk (shiftWord m le_rfl v ++ shiftWord 0 (by omega) u)) := by
  have hσ : ∀ (i j : Fin (m + m' - 1)) (b c : Bool), i.val + 2 ≤ j.val →
      Commute (cond b (BraidGroup.σ i : BraidGroup (m + m')) (BraidGroup.σ i)⁻¹)
        (cond c (BraidGroup.σ j) (BraidGroup.σ j)⁻¹) := fun i j b c h => by
    have h1 : Commute (BraidGroup.σ i : BraidGroup (m + m')) (BraidGroup.σ j) :=
      BraidGroup.σ_comm h
    cases b <;> cases c <;> simpa using h1
  rw [mk_mk, mk_mk, List.map_append, List.map_append, List.prod_append, List.prod_append]
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  simp only [shiftWord, List.map_map, List.mem_map, Function.comp_apply] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  exact hσ _ _ _ _ (by simp only; omega)

end Published3.ShiftWordSanity
