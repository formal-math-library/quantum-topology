import Canon.TangleGeneral.Assembly.Proofs.InputsPairs
import Canon.TangleGeneral.Higher.Proofs.Meets.MiddleEquivalence

/-!
# The aligned pairs below the top axis at the standard marks

Below the top axis the middles of the meets read the turns by weak equivalences, so the meets at
the step of an axis have aligned pairs restricted from the old data over the rows at the standard
mark of the axis.

## Main results

* `TangleGeneral.Higher.hasAlignedPairs_rowMark`: **the pairs below the top axis.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Generation (cubeOld_le_region)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}

/-- **Below the top axis the meets have aligned pairs restricted from the old data over the rows
at the standard mark.** -/
theorem hasAlignedPairs_rowMark (hp : (p : ℕ) ≤ m) :
    HasAlignedPairs (birthOldCells (𝟙 _) (cubeOld_le_region (k + m)) hp
      (readsRows_rowCovectors (k := k) p ⟨1, Matrix.PosDef.one⟩ 0)) :=
  hasAlignedPairs_rowMark_of_readings hp fun _ _ _ hone d t ↦
    isWeakEquivalence_meetSlot_reading hp hone (readsRows_rowCovectors p _ _) rfl rfl
      (fun _ ↦ rowMark_lastUnit) d t

end TangleGeneral.Higher

end
