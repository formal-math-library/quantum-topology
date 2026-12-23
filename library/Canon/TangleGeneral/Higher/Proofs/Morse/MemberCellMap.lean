import Canon.TangleGeneral.Higher.Proofs.Members.CellMap
import Canon.TangleGeneral.Higher.Proofs.Morse.Member
import Canon.TangleGeneral.Higher.Proofs.Pairs.Cells

/-!
# The origin in the selected boxes of a cell

## Main results

* `TangleGeneral.Higher.zero_mem_boxFamily_of_not_isOnBoundary`: off the boundary of the cell the
  selected intervals surround the origin.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Generation (IsOnBoundary)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- Off the boundary of the cell the selected intervals surround the origin. -/
theorem zero_mem_boxFamily_of_not_isOnBoundary {K : Fin (k + (n + 1)) → SimplexCategory}
    (x : K ⟶ cellIndex (k + n + 1) (k + n + 1))
    (hb : ¬ IsOnBoundary (cellIndex (k + n + 1) (k + n + 1)) x) {l : ℕ} (s : ExtSimplex l) :
    ((0 : Fin (k + (n + 1)) → ℝ), s) ∈ boxFamily fun i ↦
      (standardIntervals (capLengths k n i) l).reindex (x i).toOrderHom := fun i ↦ by
  rw [IsOnBoundary, mem_representableBoundaryPresheaf_iff, not_exists] at hb
  obtain ⟨a, ha⟩ := not_not.1 (hb i) 0
  obtain ⟨b, hb'⟩ := not_not.1 (hb i) (Fin.last _)
  have h₀ : (x i).toOrderHom 0 = 0 :=
    le_antisymm (ha ▸ (x i).toOrderHom.monotone (Fin.zero_le a)) (Fin.zero_le _)
  have h₁ : (x i).toOrderHom (Fin.last _) = Fin.last _ :=
    le_antisymm (Fin.le_last _) (hb' ▸ (x i).toOrderHom.monotone (Fin.le_last b))
  show (standardIntervals (capLengths k n i) l).a ((x i).toOrderHom 0) s < 0 ∧
    0 < (standardIntervals (capLengths k n i) l).b ((x i).toOrderHom (Fin.last _)) s
  rw [h₀, h₁]
  simp [standardIntervals, capLengths_eq]

end TangleGeneral.Higher
