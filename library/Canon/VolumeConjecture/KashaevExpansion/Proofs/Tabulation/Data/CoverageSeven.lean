import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.RowsSevenA
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.RowsSevenB
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.RowsSevenC
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.RowsSevenD
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ShadowCover

/-!
# The rows cover the shadows with seven crossings

The pairings are visited depth first below each of the beginnings of length two, one check of the
kernel for each beginning, so that none keeps the whole enumeration.

* `VolumeConjecture.Expansion.SignedWord.rowsSeven`: the four parts of the table.
* `VolumeConjecture.Expansion.SignedWord.rowsSeven_settle`, `shadows_seven_subset`.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Chains for shadows with seven crossings, all parts. -/
def rowsSeven : List ((List ℕ × List Bool) × List (List Bool × List Move)) :=
  rowsSevenA ++ rowsSevenB ++ rowsSevenC ++ rowsSevenD

/-- The chains of `rowsSeven` are checked. -/
theorem rowsSeven_settle : ∀ row ∈ rowsSeven, KernelChecker.rowTest 7 targetsSeven row = true := by
  intro row h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      exacts [rowsSevenA_settle _ h, rowsSevenB_settle _ h]
    · exact rowsSevenC_settle _ h
  · exact rowsSevenD_settle _ h

/-- The beginnings of length two of the pairings of fourteen positions. -/
theorem pairingPrefixes_fourteen_two : pairingPrefixes 14 2 =
    [3, 5, 7, 9, 11].flatMap fun i => [4, 6, 8, 10, 12].map fun j => [i, j] := by
  decide +kernel

/-- The shadows with seven crossings whose first partner is `3` have their rows. -/
theorem covers_three :
    ∀ j ∈ [4, 6, 8, 10, 12], KernelChecker.covers 7 (rowsSeven.map Prod.fst) 12 [3, j] = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The shadows with seven crossings whose first partner is `5` have their rows. -/
theorem covers_five :
    ∀ j ∈ [4, 6, 8, 10, 12], KernelChecker.covers 7 (rowsSeven.map Prod.fst) 12 [5, j] = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The shadows with seven crossings whose first partner is `7` have their rows. -/
theorem covers_seven :
    ∀ j ∈ [4, 6, 8, 10, 12], KernelChecker.covers 7 (rowsSeven.map Prod.fst) 12 [7, j] = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The shadows with seven crossings whose first partner is `9` have their rows. -/
theorem covers_nine :
    ∀ j ∈ [4, 6, 8, 10, 12], KernelChecker.covers 7 (rowsSeven.map Prod.fst) 12 [9, j] = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The shadows with seven crossings whose first partner is `11` have their rows. -/
theorem covers_eleven :
    ∀ j ∈ [4, 6, 8, 10, 12], KernelChecker.covers 7 (rowsSeven.map Prod.fst) 12 [11, j] = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Every shadow with seven crossings has its row. -/
theorem shadows_seven_subset : ∀ s ∈ shadows 7, s ∈ rowsSeven.map Prod.fst := by
  refine KernelChecker.subset_of_covers 12 2 rfl ?_
  simp only [show 2 * 7 = 14 from rfl, pairingPrefixes_fourteen_two, List.mem_flatMap,
    List.mem_map]
  rintro _ ⟨i, hi, j, hj, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  exacts [covers_three j hj, covers_five j hj, covers_seven j hj, covers_nine j hj,
    covers_eleven j hj]

end VolumeConjecture.Expansion.SignedWord
