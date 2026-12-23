import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Loops

/-!
# Choices of values for the loops of the pants system

For a row of items there are values of the cuts and of the holes which separate a bay from the
section below its hole, and others which separate a cut from its dual.

## Main results

* `Canon.StandardSurface.exists_bayChoice`
* `Canon.StandardSurface.exists_cutChoice`
-/

noncomputable section

open Equiv

namespace Canon.StandardSurface

/-- Values of cuts and holes which separate the bay about a middle item from the section below
it. -/
theorem exists_bayChoice {n i : ℕ} (hi : 1 ≤ i) (hin : i + 2 ≤ n) :
    ∃ Q η : ℕ → Perm (Fin 5), Q 0 = 1 ∧ Commute rimValue (Q n) ∧
      (∀ m, Commute (η m) (Q (m + 1) * (Q m)⁻¹)) ∧
      IsSeparated (Q i * rimValue * (Q i)⁻¹) (η i) (Q (i + 1) * rimValue * (Q (i + 1))⁻¹)
        rimValue := by
  refine ⟨fun m => if m = i then bayValues.1 else if m = i + 1 then bayValues.2 else 1,
    fun m => if m = i then swap 0 3 else 1, ?_, ?_, fun m => ?_, ?_⟩
  · simp [show ¬(0 = i) by omega]
  · simp [show ¬(n = i) by omega, show ¬(n = i + 1) by omega]
  · rcases eq_or_ne m i with rfl | hm
    · simpa [show ¬(m + 1 = m) by omega] using isSeparated_bay.2
    · simp [hm]
  · simpa [show ¬(i + 1 = i) by omega] using isSeparated_bay.1

/-- Values of cuts and holes which separate a cut from its dual, whose ends lie on the segments
before and after the neighbouring items, or on the outermost holes. -/
theorem exists_cutChoice {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∃ Q η : ℕ → Perm (Fin 5), Q 0 = 1 ∧ Commute rimValue (Q n) ∧
      (∀ m, Commute (η m) (Q (m + 1) * (Q m)⁻¹)) ∧
      IsSeparated (Q k * rimValue * (Q k)⁻¹)
        (if k = 1 then η 0 else Q (k - 1) * rimValue * (Q (k - 1))⁻¹) rimValue
        (if k + 1 = n then η k else Q (k + 1) * rimValue * (Q (k + 1))⁻¹) := by
  by_cases h1 : k = 1 <;> by_cases hn : k + 1 = n
  · subst h1
    refine ⟨fun m => if m = 1 then pairValues.1 else 1,
      fun m => if m = 1 then pairValues.2 else 1, by simp, ?_, fun m => ?_, ?_⟩
    · simp [show ¬(n = 1) by omega]
    · rcases eq_or_ne m 1 with rfl | hm
      · simpa using isSeparated_pair.2
      · simp [hm]
    · simpa [hn] using isSeparated_pair.1
  · subst h1
    refine ⟨fun m => if m = 1 then endValues.1 else if m = 2 then endValues.2.2 else 1,
      fun m => if m = 0 then endValues.2.1 else 1, by simp, ?_, fun m => ?_, ?_⟩
    · simp [show ¬(n = 1) by omega, show ¬(n = 2) by omega]
    · rcases eq_or_ne m 0 with rfl | hm
      · simpa using isSeparated_end.2
      · simp [hm]
    · simpa [hn] using isSeparated_end.1
  · refine ⟨fun m => if m = k then endValues.1 else if m = k - 1 then endValues.2.2 else 1,
      fun m => if m = k then endValues.2.1 else 1, ?_, ?_, fun m => ?_, ?_⟩
    · simp [show ¬(0 = k) by omega, show ¬(0 = k - 1) by omega]
    · simp [show ¬(n = k) by omega, show ¬(n = k - 1) by omega]
    · rcases eq_or_ne m k with rfl | hm
      · simpa [show ¬(m + 1 = m) by omega, show ¬(m + 1 = m - 1) by omega] using
          isSeparated_end.2.inv_right
      · simp [hm]
    · simpa [h1, hn, show ¬(k - 1 = k) by omega] using isSeparated_end.1.swap_right
  · refine ⟨fun m => if m = k - 1 then cutValues.1 else if m = k then cutValues.2.1
      else if m = k + 1 then cutValues.2.2 else 1, fun _ => 1, ?_, ?_, fun m => ?_, ?_⟩
    · simp [show ¬(0 = k) by omega, show ¬(0 = k - 1) by omega]
    · simp [show ¬(n = k) by omega, show ¬(n = k - 1) by omega, show ¬(n = k + 1) by omega]
    · exact Commute.one_left _
    · simpa [h1, hn, show ¬(k = k - 1) by omega, show ¬(k + 1 = k - 1) by omega] using
        isSeparated_cut

end Canon.StandardSurface

end
