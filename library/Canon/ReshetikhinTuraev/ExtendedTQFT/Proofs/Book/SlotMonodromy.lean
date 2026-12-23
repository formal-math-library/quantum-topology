/-
The monodromies of framed pure braids as maps which fix the points far from the slots.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPlane
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.FramedQuotient

/-!
# The monodromies fix the points far from the slots

## Main results

* `PlanarBook.isSlotMap_framedMonodromy`: the monodromy of a framed braid word.
-/

open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.PlanarBook

variable {n : ℕ}

/-- The map of a letter fixes the points far from the slots. -/
theorem letterTurn_of_notMem (a : Fin (n - 1) × Bool) (s : ℝ) {p : ℂ} (hp : p ∉ slotDisc n) :
    letterTurn a s p = p := by
  have ha : a.1.val + 1 < n := by omega
  have h₀ : ∀ {k : ℕ}, k < n → (1 / 8 : ℝ) ^ 2 ≤ Complex.normSq (p - k) := fun {k} hk => by
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (by norm_num) (le_of_not_gt fun h => hp ?_) 2
    exact mem_slotDisc_of_near hk (by linarith)
  rw [letterTurn, rot_of_ge _ (by norm_num) (h₀ ha), rot_of_ge _ (by norm_num) (h₀ (by omega)),
    rot_of_ge _ (by norm_num)]
  rw [Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (by norm_num) ?_ 2
  rw [mem_slotDisc, not_le] at hp
  have ha' : (a.1.val : ℝ) + 2 ≤ n := by exact_mod_cast ha
  have h₁ : ‖centre a - ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)‖ ≤ n / 2 - 1 := by
    rw [show centre a - ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) = ((a.1.val + 1 - n / 2 : ℝ) : ℂ) by
      rw [centre]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(a.1.val.cast_nonneg : (0 : ℝ) ≤ _)]
  have h₂ := norm_add_le (p - centre a) (centre a - ((((n : ℝ) - 1) / 2 : ℝ) : ℂ))
  rw [sub_add_sub_cancel] at h₂
  linarith

/-- **The monodromy of a framed braid word fixes the points far from the slots.** -/
theorem isSlotMap_framedMonodromy (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ) :
    IsSlotMap n (framedMonodromy w κ) where
  injective := framedMonodromy_injective κ
  eq_of_notMem p hp := by
    rw [framedMonodromy, holeTurn_of_far κ fun k => le_of_not_gt fun h =>
      hp (mem_slotDisc_of_near k.isLt (by linarith)), monodromy]
    generalize (w.length : ℝ) = s
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => rw [turn, letterTurn_of_notMem a s hp, ih]

end FurtherProofs.PlanarBook
