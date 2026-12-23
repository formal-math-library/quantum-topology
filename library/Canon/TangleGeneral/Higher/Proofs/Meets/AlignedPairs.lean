import Canon.TangleGeneral.Higher.Proofs.Meets.Normalise
import Canon.TangleGeneral.Higher.Proofs.Meets.Param
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCells

/-!
# The aligned pairs of the meets from configurations over the frames of the meets

The parameters of a meet lie over those of the rows.  So when the old data over the rows are
restricted from one family, the meets with the identity have aligned pairs as soon as, over the
parameters of each, pairs attach whose old data are in the component of the flat ones.

## Main results

* `TangleGeneral.Higher.hasAlignedPairs_of_meetFrameSet`: **aligned pairs over the frames.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Generation (cubeOld cubeRegion cubeOld_le_long cubeLong_le)
open TangleGeneral.Local (Sub IsPairAttached)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous (markedSub markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}

/-- **The meets with the identity have aligned pairs** restricted from a family which restricts to
the flat old data over the rows, when over the frames of each meet pairs attach whose old data
are in the component of the flat ones. -/
theorem hasAlignedPairs_of_meetFrameSet (hle : cubeOld (k + m) ≤ cubeRegion (k + m))
    (hp : (p : ℕ) ≤ m) {v : Mark k (m + 1)} (hv : ReadsRows p v) {B₁ : SSet.{0}}
    {u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
      (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram}
    (θ : (rowFrameSet k (m + 1) p : SSet.{0}) ⟶ B₁)
    (hθ : Functor.whiskerLeft (shape (cubeOld (k + m))).toDiagram
        ((tensoringRight SSet.{0}).map θ) ≫ u₁ = birthOldCells (𝟙 _) hle hp hv)
    (h : ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
      ∀ (s : Finset ℕ), (∃ i : s, g i = 1) →
        ∃ w : (shape (cubeOld (k + m))).toDiagram ⋙
            tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0}) ⟶
          (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram,
          IsPairAttached w
            (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m)))
              (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0})))
            (Functor.whiskerRight (shapeMap (cubeLong_le (k + m)))
              (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0})))
            (Sub.homOfLE (markedSub_le_joinMeet
              (G₀ := filtrationCondition k (m + 1) ((p : ℕ) + 1))
              (Gs := fun i ↦ slopeCondition k (m + 1) (g i) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))
              (fun _ ↦ rfl) {s})) ∧
          SSet.π₀.mk (mapSpace.ofHom w) = SSet.π₀.mk (mapSpace.ofHom
            (birthOldCells (meetInclusion p fun i : s ↦ g i) hle hp hv))) :
    HasAlignedPairs u₁ := fun g hg s a ha hone ↦ by
  obtain ⟨w, hw, e⟩ := h g hg s ⟨⟨a, ha⟩, hone⟩
  refine ⟨_, (meetInclusion p fun i : s ↦ g i) ≫ θ, w, hw, ?_⟩
  rw [e, Functor.map_comp, Functor.whiskerLeft_comp, Category.assoc, hθ,
    whiskerLeft_birthOldCells, Category.comp_id]

end TangleGeneral.Higher

end
