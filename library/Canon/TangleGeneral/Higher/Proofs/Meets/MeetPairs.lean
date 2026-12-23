import Canon.TangleGeneral.Higher.Proofs.Meets.AlignedPairs
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetStep
import Canon.TangleGeneral.Higher.Proofs.Meets.MovedFormed
import Canon.TangleGeneral.Higher.Proofs.Meets.OldShear
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadEquivalence
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotEndStage
import Canon.TangleGeneral.Higher.Proofs.Meets.UpperLeft

/-!
# The pairs of a meet

Below the top axis, the moved configurations over the parameters of a meet with the identity attach
pairs from the earlier step to the meet, with old data in the component of the flat ones, as soon
as the slots of births read by turns are models of the turns of the meet: the scaled turns of the
moved configurations and of the slots of Morse points are all of these.  So the meets have aligned
pairs.

## Main results

* `TangleGeneral.Higher.exists_isPairAttached_slopeMeet`: **the pairs of one meet.**
* `TangleGeneral.Higher.hasAlignedPairs_of_readings`: **the aligned pairs of the meets.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Diagram Sub IsPairAttached)
open TangleGeneral.Generation (OffBoundary newPart partSlot IsAttached pairIntervals)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ i : s, g i = 1)
  {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
  (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)

include hp hv hv₂ hv₃ hlast

/-- The moved configurations are formed. -/
theorem meetConfiguration_formed {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙
      tensorRight (meetParameters p g s)).obj K).obj L) :
    (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) p))
        (fun g' _ h ↦ h.restrict g')).Mem (((meetConfiguration hone v).app K).app L z) :=
  (meetPairFamily_mem_birthFormedSub (g := fun i : s ↦ g i) hp hone hv hv₂ hv₃ hlast
    (memberwiseSub (fun _ ↦ True) fun _ _ _ ↦ trivial) z fun _ ↦ trivial).1

/-- **The pairs of a meet with the identity**, up to the equivalences of the readings. -/
theorem exists_isPairAttached_slopeMeet
    (hle : cubeOld (k + m) ≤ cubeRegion (k + m))
    (hrZ : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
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
    ∃ w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight (meetParameters p g s) ⟶
        (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram,
      IsPairAttached w
      (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m)))
        (tensorRight (meetParameters p g s)))
      (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight (meetParameters p g s)))
      (Sub.homOfLE (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) ((p : ℕ) + 1))
        (Gs := fun i ↦ slopeCondition k (m + 1) (g i) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))
        (fun _ ↦ rfl) {s})) ∧
      SSet.π₀.mk (mapSpace.ofHom w) = SSet.π₀.mk (mapSpace.ofHom
        (birthOldCells (meetInclusion p fun i : s ↦ g i) hle hp hv)) := by
  obtain ⟨w₀, hfirst⟩ := exists_isAttached_upperLeft_meetCells hp hone hv hlast
    (fun z ↦ meetConfiguration_formed hp hone hv hv₂ hv₃ hlast z)
    (fun hmem ↦ isWeakEquivalence_scaledReadIn_meet hone hv₃ hmem)
    fun _ t ↦ isWeakEquivalence_slotTurnReading hone hp t
  refine ⟨meetOldCells hp hone hv,
    isPairAttached_slopeMeet_of_moving hone _
      (meetCells_old hp hone hv hlast fun z ↦
        meetConfiguration_formed hp hone hv hv₂ hv₃ hlast z)
      (meetBend hone v)
      (cellPathEnd_meetBend hp hone hv hlast fun z ↦
        meetConfiguration_formed hp hone hv hv₂ hv₃ hlast z)
      hfirst
      (not_mem_meetBend_start hone v) (meetBend_mem_finish hone v)
      (not_mem_meetBend_middle hone v) (fun l y ↦ ?_)
      (fun d {_} z hz ↦ meetBend_mem_star hone v d z hz)
      (meetPairFamily p hone) (meetMarks hone v) pairIntervals_spatial
      (isPlacedOver_meetPairFamily hone)
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) ?_
      (fun hmem ↦ isWeakEquivalence_scaledReadIn_meet hone hv₃ hmem) hrZ,
    π₀_mk_movedOldCells_shearMarks (fun z ↦ meetValue hone z)
      (fun z ↦ contDiff_meetValue hone z) (fun z ↦ exists_isRowPositive_meetValue hone z)
      (fun φ z s ↦ meetValue_map hone z φ s) (meetInclusion p fun i : s ↦ g i) hle hp hv
      (meetWeights hone)⟩
  · have h := (meetMovingFamily_mem_birthFormedSub (g := fun i : s ↦ g i) hp hone hv hv₂ hv₃
      hlast
      (memberwiseSub (fun _ ↦ True) fun _ _ _ ↦ trivial)
      (K := op (cubeIndex (k + m + 2))) (L := l) (ULift.up (𝟙 _), y) fun _ ↦ trivial).1
    exact ⟨h, formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ h⟩
  · exact cellPathEnd_meetBend hp hone hv hlast fun z ↦
      meetConfiguration_formed hp hone hv hv₂ hv₃ hlast z


variable {B₁ : SSet.{0}}
  {u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
    (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram}

/-- **The meets with the identity have aligned pairs** restricted from a family which restricts to
the flat old data over the rows, up to the equivalences of their readings. -/
theorem hasAlignedPairs_of_readings (hle : cubeOld (k + m) ≤ cubeRegion (k + m))
    (θ : (rowFrameSet k (m + 1) p : SSet.{0}) ⟶ B₁)
    (hθ : Functor.whiskerLeft (shape (cubeOld (k + m))).toDiagram
        ((tensoringRight SSet.{0}).map θ) ≫ u₁ = birthOldCells (𝟙 _) hle hp hv)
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
    HasAlignedPairs u₁ :=
  hasAlignedPairs_of_meetFrameSet hle hp hv θ hθ fun g hg s hone ↦
    exists_isPairAttached_slopeMeet hp hone hv hv₂ hv₃ hlast hle (hrZ g hg s hone)

end TangleGeneral.Higher

end
