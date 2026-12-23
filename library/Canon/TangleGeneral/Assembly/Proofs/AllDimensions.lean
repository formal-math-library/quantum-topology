import Canon.TangleGeneral.Assembly.Proofs.InputsMiddle
import Canon.TangleGeneral.Assembly.Proofs.StepAllDimensions
import Canon.TangleGeneral.Assembly.Proofs.StepPoleCaps
import Canon.TangleGeneral.Assembly.Proofs.StepPoleCornerStart
import Canon.TangleGeneral.Higher.Proofs.Meets.TopHrZ

/-!
# Evaluation at the origin in every dimension

The caps on the band of a step are a trivial fibration at the cut members, so evaluation at the
origin is an equivalence in every dimension once the meets with the identity have aligned pairs.
They have them at the standard marks below the top axis and with either sign at it, so it is an
equivalence in every codimension and dimension.

## Main results

* `TangleGeneral.Higher.evOriginEquivalence_of_pairs`: **every dimension from the aligned pairs.**
* `TangleGeneral.Higher.evOriginEquivalence`: **evaluation at the origin in every dimension.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherTangle
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Generation (cubeOld_le_region)

noncomputable section

namespace TangleGeneral.Higher

/-- **Every codimension and dimension from the aligned pairs**: those restricted from the births
at the standard marks below the top axis and from those with either sign at it. -/
theorem evOriginEquivalence_of_pairs
    (hpairs : ∀ c m (p : Fin (m + 2)) (hp : (p : ℕ) ≤ m), HasAlignedPairs
      (birthOldCells (k := c + 1) (n := m) (𝟙 _) (cubeOld_le_region (c + 1 + m)) hp
        (readsRows_rowCovectors p ⟨1, Matrix.PosDef.one⟩ 0)))
    (htop : ∀ c m, HasAlignedPairs (signedOldCells (k := c + 1) (n := m)
      (⟨1, Matrix.PosDef.one⟩ : InnerProduct (c + 1 + (m + 2)))
      (𝟙 (rowFrameSet (c + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0}))
      (cubeOld_le_region (c + 1 + m)))) :
    ∀ k n, EvOriginEquivalence k n :=
  evOriginEquivalence_of_alignedPairs hpairs htop fun c m _ hQ _ hC r hg ↦
    rlp_bandCaps_of_sphereCaps (stepCutMembers (c + 1) m) (hQ m le_rfl)
      (fun _ _ ht _ he d ↦ Values.cutMove_zero_cutBandMembers (𝟙 _) ht he d) hC r hg

/-- **Evaluation at the origin is an equivalence in every codimension and dimension.** -/
theorem evOriginEquivalence (k n : ℕ) : EvOriginEquivalence k n :=
  evOriginEquivalence_of_pairs (fun _ _ _ hp ↦ hasAlignedPairs_rowMark hp)
    (fun _ _ ↦ hasAlignedPairs_signedOldCells_top _ _) k n

end TangleGeneral.Higher

end
