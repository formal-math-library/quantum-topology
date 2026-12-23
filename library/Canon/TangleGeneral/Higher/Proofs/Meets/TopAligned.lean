import Canon.TangleGeneral.Higher.Proofs.Meets.Normalise
import Canon.TangleGeneral.Higher.Proofs.Meets.Param
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigned

/-!
# The aligned pairs of the meets at the top axis

At the top axis the parameters of a meet with a sign lie over those of the rows with a sign.  So
the meets with the identity have pairs restricted from the old data with either sign as soon as,
over the parameters of each, pairs attach whose old data are in the component of these.

## Main results

* `TangleGeneral.Higher.hasAlignedPairs_signedOldCells`: **aligned pairs at the top axis.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismGeneral.Generation (cubeOld cubeRegion cubeOld_le_long cubeLong_le)
open TangleGeneral.Local (Sub IsPairAttached)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous (markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {S S' : SSet.{0}}

/-- The map of parameters with a sign of a map of parameters. -/
abbrev withSignMap (f : S ⟶ S') : withSign S ⟶ withSign S' :=
  f ▷ (Functor.const SimplexCategoryᵒᵖ).obj Bool

variable (G : InnerProduct (k + (m + 2))) (hle : cubeOld (k + m) ≤ cubeRegion (k + m))

/-- **Old data with a sign restrict** along maps of the parameters. -/
theorem whiskerLeft_withSignMap_signedOldCells (f : S ⟶ S')
    (ι : S' ⟶ (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0})) :
    Functor.whiskerLeft (shape (cubeOld (k + m))).toDiagram
        ((tensoringRight SSet.{0}).map (withSignMap f)) ≫ signedOldCells G ι hle =
      signedOldCells G (f ≫ ι) hle :=
  rfl

/-- **The meets with the identity at the top axis have aligned pairs** restricted from the old
data with either sign, when over the parameters of each meet with a sign pairs attach whose old
data are in the component of these. -/
theorem hasAlignedPairs_signedOldCells
    (h : ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
      ∀ (s : Finset ℕ), (∃ i : s, g i = 1) →
        ∃ w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight (withSign
            (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0})) ⟶
          (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).toDiagram,
          IsPairAttached w
            (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight (withSign
              (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))))
            (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight (withSign
              (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))))
            (Sub.homOfLE (markedSub_le_joinMeet
              (G₀ := filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
              (Gs := fun i ↦
                slopeCondition k (m + 1) (g i) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
              (baseMap 0 k (m + 2)) (fun _ ↦ rfl) {s})) ∧
          SSet.π₀.mk (mapSpace.ofHom w) = SSet.π₀.mk (mapSpace.ofHom
            (signedOldCells G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i) hle))) :
    HasAlignedPairs (signedOldCells G
      (𝟙 (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0})) hle) := fun g hg s a ha hone ↦ by
  obtain ⟨w, hw, e⟩ := h g hg s ⟨⟨a, ha⟩, hone⟩
  refine ⟨_, withSignMap (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i), w, hw, ?_⟩
  rw [e, whiskerLeft_withSignMap_signedOldCells, Category.comp_id]

end TangleGeneral.Higher

end
