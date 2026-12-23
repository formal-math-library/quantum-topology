/-
The letters of braid words and the turns about the slots as maps which fix the points far from the
slots.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.FramedWord
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotMonodromy

/-!
# Letters and turns with one more slot in front

The map of a letter of a braid word and the turn about a slot fix the points far from the slots.
With one more slot in front they are shifted by `1`.

## Main results

* `PlanarBook.letterTurn_succ`, `PlanarBook.holeTurn_single_succ`: one more slot in front.
-/

open Complex (normSq I)
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.PlanarBook

/-! ### Letters -/

/-- A turn about a shifted centre. -/
theorem rot_add_one (c : ℂ) (a b φ : ℝ) (p : ℂ) :
    rot (1 + c) a b φ p = 1 + rot c a b φ (p - 1) := by
  rw [rot, rot, sub_sub]
  ring

variable {n : ℕ}

/-- The map of a letter with one more slot in front. -/
theorem letterTurn_succ (i : Fin n) (e : Bool) (s : ℝ) (p : ℂ) :
    letterTurn (Monodromy.letter i.succ e) s p =
      1 + letterTurn (Monodromy.letter i e) s (p - 1) := by
  have h₀ : (((Monodromy.letter i.succ e).1.val : ℕ) : ℂ) = 1 + (Monodromy.letter i e).1.val := by
    simp [Monodromy.letter, add_comm]
  have h₁ : (((Monodromy.letter i.succ e).1.val + 1 : ℕ) : ℂ) =
      1 + ((Monodromy.letter i e).1.val + 1 : ℕ) := by
    rw [Nat.cast_add, h₀]
    push_cast
    ring
  have h₂ : centre (Monodromy.letter i.succ e) = 1 + centre (Monodromy.letter i e) := by
    rw [centre, centre, h₀]
    ring
  rw [letterTurn, letterTurn, h₀, h₁, h₂, rot_add_one, rot_add_one, rot_add_one,
    add_sub_cancel_left, add_sub_cancel_left]
  rfl

/-- The map of a letter fixes the points far from the slots. -/
theorem isSlotMap_letterTurn (a : Fin (n - 1) × Bool) : IsSlotMap n (letterTurn a 1) where
  injective := Function.LeftInverse.injective (letterTurnInv_letterTurn a 1)
  eq_of_notMem _ := letterTurn_of_notMem a 1

/-! ### Turns about the slots -/

/-- One full turn about the slot `0`. -/
abbrev firstTurn : ℂ → ℂ :=
  holeTurn (fun _ : Fin 1 => 1) 1

/-- Turns about the slots fix the points far from them. -/
theorem isSlotMap_holeTurn (κ : Fin n → ℤ) : IsSlotMap n (holeTurn κ 1) where
  injective := holeTurn_injective κ 1
  eq_of_notMem p hp := holeTurn_of_far κ fun k => by
    by_contra hk
    exact hp (mem_slotDisc_of_near k.2 (by linarith [not_le.1 hk]))

/-- One full turn about the slot `0` fixes the points far from it. -/
theorem isSlotMap_firstTurn : IsSlotMap 1 firstTurn :=
  isSlotMap_holeTurn _

/-- A turn about the slots without the first. -/
theorem holeTurn_of_zero {κ : Fin (n + 1) → ℤ} (h : κ 0 = 0) (t : ℝ) (p : ℂ) :
    holeTurn κ t p = 1 + holeTurn (κ ∘ Fin.succ) t (p - 1) := by
  have e : ∀ k : Fin n, p - ((k.succ.val : ℕ) : ℂ) = p - 1 - k.val := fun k => by
    rw [Fin.val_succ]
    push_cast
    ring
  rw [holeTurn, holeTurn, Fin.sum_univ_succ]
  simp only [e, turnFactor, h, Function.comp_apply]
  simp
  ring

/-- One turn about the first slot. -/
theorem holeTurn_single_zero (p : ℂ) :
    holeTurn (Pi.single (0 : Fin (n + 1)) 1) 1 p = firstTurn p := by
  rw [holeTurn, firstTurn, holeTurn, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
  · simp [turnFactor]
  · simp [turnFactor]

/-- One turn about a slot with one more slot in front. -/
theorem holeTurn_single_succ (i : Fin n) (p : ℂ) :
    holeTurn (Pi.single i.succ 1) 1 p = 1 + holeTurn (Pi.single i 1) 1 (p - 1) := by
  rw [holeTurn_of_zero (by simp), show (Pi.single i.succ 1 : Fin (n + 1) → ℤ) ∘ Fin.succ =
    Pi.single i 1 from funext fun k => by simp [Pi.single_apply]]

end FurtherProofs.PlanarBook
