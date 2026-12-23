import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.RowsSix
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.RowsSmall
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ShadowCover

/-!
# The rows cover the shadows with three to six crossings

* `VolumeConjecture.Expansion.SignedWord.shadows_three_subset`, `shadows_four_subset`,
  `shadows_five_subset`, `shadows_six_subset`.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Every shadow with three crossings has its row. -/
theorem shadows_three_subset : ∀ s ∈ shadows 3, s ∈ rowsThree.map Prod.fst :=
  KernelChecker.subset_of_covers 6 0 rfl (by decide +kernel)

/-- Every shadow with four crossings has its row. -/
theorem shadows_four_subset : ∀ s ∈ shadows 4, s ∈ rowsFour.map Prod.fst :=
  KernelChecker.subset_of_covers 8 0 rfl (by decide +kernel)

/-- Every shadow with five crossings has its row. -/
theorem shadows_five_subset : ∀ s ∈ shadows 5, s ∈ rowsFive.map Prod.fst :=
  KernelChecker.subset_of_covers 10 0 rfl (by decide +kernel)

/-- Every shadow with six crossings has its row. -/
theorem shadows_six_subset : ∀ s ∈ shadows 6, s ∈ rowsSix.map Prod.fst :=
  KernelChecker.subset_of_covers 12 0 rfl (by decide +kernel)

end VolumeConjecture.Expansion.SignedWord
