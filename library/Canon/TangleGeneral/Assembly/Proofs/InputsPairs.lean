import Canon.TangleGeneral.Assembly.Proofs.StepInstance
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPairs

/-!
# The aligned pairs of the steps at the standard marks of the rows

The standard mark of an axis below the top one has the covectors of the rows, the standard inner
product and no offset.  So the meets at the step of an axis have aligned pairs restricted from the
old data of births with this mark as soon as their readings are equivalences, and those at the
first step are then restricted from the old data of the step.

## Main definitions

* `TangleGeneral.Higher.rowMark`: the standard mark of an axis.

## Main results

* `TangleGeneral.Higher.hasAlignedPairs_stepOldCells`: **the first step.**
* `TangleGeneral.Higher.hasAlignedPairs_rowMark_of_readings`: **the pairs at the standard marks.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (OffBoundary newPart partSlot cubeOld_le_region)
open TangleGeneral.Values (shape)
open TangleGeneral.Glued (withConstPaths)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

/-- **The standard mark of an axis**: the covectors of the rows, the standard inner product and no
offset. -/
abbrev rowMark (k n : ℕ) (p : Fin (n + 2)) : Mark k (n + 1) :=
  (rowCovectors p, ⟨1, Matrix.PosDef.one⟩, 0)

/-- Its covectors of the rows vanish on the last axis. -/
theorem rowMark_lastUnit {k n : ℕ} {p b : Fin (n + 2)} (hb : b ≤ p) :
    (rowMark k n p).1 b ⬝ᵥ lastUnit k (n + 1) = 0 := by
  have h : (b : ℕ) ≤ p := hb
  simp [lastUnit, rowCovectors]
  omega

variable {k m : ℕ} {p : Fin (m + 2)}

/-- **The meets of the first step have aligned pairs restricted from the old data of the step**
when they have them restricted from those over the rows. -/
theorem hasAlignedPairs_stepOldCells {v : Mark k (m + 1)} {hv : ReadsRows (0 : Fin (m + 2)) v}
    (h : HasAlignedPairs (birthOldCells (𝟙 _) (cubeOld_le_region (k + m)) (Nat.zero_le m) hv)) :
    HasAlignedPairs (stepOldCells hv) := fun g hg s a ha hone ↦ by
  obtain ⟨B, ρ, u, hu, e⟩ := h g hg s a ha hone
  refine ⟨B, ρ ≫ withConstPaths (shearedFrames (0 : Fin (m + 2))), u, hu, e.trans ?_⟩
  refine congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f))
    (((whiskerLeft_birthOldCells _ _ _ _ _).trans ?_).trans (whiskerLeft_stepOldCells hv ρ).symm)
  rw [Category.comp_id]

/-- **Below the top axis the meets have aligned pairs restricted from the old data over the rows
with the standard mark**, when their readings are equivalences. -/
theorem hasAlignedPairs_rowMark_of_readings (hp : (p : ℕ) ≤ m)
    (hrZ : ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
      ∀ (s : Finset ℕ) (hone : ∃ i : s, g i = 1),
        ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
        (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d),
        Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
            (show birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
                  (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
                  IsStarMember d ⊓
                newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
                  (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
                    (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
              newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))).mem_of_simplicial d
              from inf_le_right) ≫
            (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
          meetMiddleReading hone d)) :
    HasAlignedPairs (birthOldCells (𝟙 _) (cubeOld_le_region (k + m)) hp
      (readsRows_rowCovectors (k := k) p ⟨1, Matrix.PosDef.one⟩ 0)) :=
  hasAlignedPairs_of_readings hp (readsRows_rowCovectors p _ _) rfl rfl
    (fun _ ↦ rowMark_lastUnit) (cubeOld_le_region (k + m)) (𝟙 _)
    (by rw [whiskerLeft_birthOldCells, Category.comp_id]) hrZ

end TangleGeneral.Higher

end
