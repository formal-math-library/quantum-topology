import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.TailReach
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMiddleLeg
import Canon.TangleGeneral.Higher.Proofs.Meets.TopPairsBinding
import Canon.TangleGeneral.Higher.Proofs.Meets.TopRelabel

/-!
# The leg of the pairs of a meet at the top axis

With the chosen map of the meet, its weights and marks of either sign the moved configurations and
long boxes are formed.  So when a deformation of the new middle of the part at the births is
reached from the squeeze and ends at graphs over planes of the meet with the intervals, height and
signed marks of the starts before the factors, releasing, relabelling, scaling and turning lead to
these starts, and the slots are read by the turns with signs by weak equivalences.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_topMeetSlot_reading_of_starts`: from reached starts.
* `TangleGeneral.Higher.isWeakEquivalence_topMeetSlot_reading_of_released`: **the leg at the top.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) (G : InnerProduct (k + (m + 2)))
  (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)

variable (g s) in
/-- The part at the births in a meet of the top axis. -/
abbrev topMeetBirths :
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex :=
  birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
    (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
    (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
      (baseMap 0 k (m + 2))) IsStarMember d

variable (g s) in
/-- Its new middle. -/
abbrev topMeetNewBirths :
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex :=
  topMeetBirths g s d ⊓
    newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))).mem_of_simplicial d

/-- **The slots are read by weak equivalences from deformations to the starts**: reached from
the squeeze and ending at the starts of the long boxes of parameters with a sign. -/
theorem isWeakEquivalence_topMeetSlot_reading_of_starts
    (T : SimplexData (topMeetNewBirths g s d : SSet))
    {last : T.Stage}
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))) T) last)
    (u : (topMeetNewBirths g s d : SSet.{0}) ⟶
      withSign (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : T.Data L),
      (T.toSimplex (last.deform (fun _ ↦ 1) D)).1 =
        ((boxStart (movedBend
          (S := withSign (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))
          (fun z ↦ meetValue hone z.1)
          (fun z ↦ contDiff_meetValue hone z.1)
          (fun z ↦ exists_isRowPositive_meetValue hone z.1)
          (fun φ z x ↦ meetValue_map hone z.1 φ x)
          (fst _ _ ≫ meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)
          (signedMarks G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i))
          (topMeetWeights hone))).app d).app L
            (ULift.up (((IsCentredStep.middleSlot
                (isCentredStep_birthMiddle (p := Fin.last (m + 1))
                  (isCentreCondition_mem (markedSub
                    (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                      (baseMap 0 k (m + 2))))) (topMeetBirths g s d)).app L (T.toSimplex D) :
              OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1,
              u.app L (T.toSimplex D)))
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show topMeetNewBirths g s d ≤ newPart (IsCentredStep.mem_of_simplicial
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2)))))) d
          from inf_le_right) ≫
        IsCentredStep.slotMap
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))) d) t).ι ≫
      topMiddleReading hone d) := by
  have := kanComplex_meetFrameSet (p := Fin.last (m + 1)) (g := fun i : s ↦ g i)
  exact isWeakEquivalence_topMeetSlot_reading_of_end G
    (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)
    (fun z ↦ meetValue hone z.1) (fun z ↦ contDiff_meetValue hone z.1)
    (fun z ↦ exists_isRowPositive_meetValue hone z.1)
    (fun φ z x ↦ meetValue_map hone z.1 φ x) (topMeetWeights hone) hone
    (fun z ↦ movedConfiguration_topMeet_mem_formed G hone z)
    (fun L y ↦ movedBend_topMeet_mem_formed G hone L y)
    (isWeakEquivalence_signedReadIn_topMeet G hone) d T hreach u hend t

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The leg of the pairs of a meet at the top axis**: a deformation reached from the squeeze to
graphs over planes of the meet with the intervals, height and signed marks of the starts before
the factors, whose values are released. -/
theorem isWeakEquivalence_topMeetSlot_reading_of_released
    (T : SimplexData (topMeetNewBirths g s d : SSet))
    {ax : Fin (k + (m + 1))} (Γ₀ : GraphChoice T ax)
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))) T) Γ₀.stage)
    (hrelease : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : T.Data L),
        planeGraphLabelled (Γ₀.isPlaneField _ D) (Γ₀.contDiff_centre _ D)
          (Γ₀.contDiff_height _ D) (Γ₀.placed _ D) Γ₀.action (Γ₀.releasedShare w D)
          (Γ₀.source (fun _ ↦ 1) D) (sectionPoints _ (Γ₀.point D) (Γ₀.point_mem (fun _ ↦ 1) D))
          (fun q ↦ Γ₀.isSource (fun _ ↦ 1) D q.1.2) ∈ (topMeetNewBirths g s d).obj L)
    (hmeet : (Γ₀.releaseChoice hrelease).EndsInMeet (Fin.last (m + 1)) fun i : s ↦ g i)
    (u : (topMeetNewBirths g s d : SSet.{0}) ⟶
      withSign (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))
    (hu : u ≫ fst _ _ = (Γ₀.releaseChoice hrelease).endFrames hmeet)
    (hend : ∀ {L} (D : T.Data L),
      let Γ := Γ₀.releaseChoice hrelease
      let z := Γ.tailFrames hmeet D
      (∀ x : ExtSimplex L.unop.len, Γ.centre (fun _ ↦ 1) D x.1 = 0) ∧
      (∀ (x : ExtSimplex L.unop.len) (y y' : Fin (k + (m + 1)) → ℝ),
        let F := startDir (smoothPoint z x).1
        let Q := meetEndProduct F (meetFraming (p := Fin.last (m + 1)) hone F)
          (meetMapFactor (Fin.last (m + 1)) hone F)
        Γ.plane (fun _ ↦ 1) D x.1 y ⬝ᵥ Q *ᵥ y' = y ⬝ᵥ Q *ᵥ Γ.plane (fun _ ↦ 1) D x.1 y') ∧
      Γ.intervals (fun _ ↦ 1) D = meetEndIntervals hone z
        ((IsCentredStep.middleSlot
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))) (topMeetBirths g s d)).app L (T.toSimplex D) :
          OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d).1 ∧
      (∀ (x : ExtSimplex L.unop.len) (y : Fin (k + (m + 1)) → ℝ),
        Γ.plane (fun _ ↦ 1) D x.1 y = y → Γ.height (fun _ ↦ 1) D (y, x.1) =
          meetStartHeight hone z ((fun i ↦ squeezeScale (Fin.last (m + 1))
            (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z x).1)) i * y i), x.1)) ∧
      ∀ x : ExtSimplex L.unop.len,
        let A := meetValue hone z x.1
        (sourceLabel (Γ.source (fun _ ↦ 1) D) (Γ.point D)
            (Γ.point_mem (fun _ ↦ 1) D) x).1.1.2 =
          (markTwistAction k (m + 1)).act
            (timesEuclid (horizontalLift (A.comp (axisShift A))))
            (shearRowMark (Fin.last (m + 1)) A ((show C(ExtSimplex L.unop.len, Mark k (m + 1))
              from (signedMarks G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)).app L
                (u.app L (T.toSimplex D))) x)))
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show topMeetNewBirths g s d ≤ newPart (IsCentredStep.mem_of_simplicial
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2)))))) d
          from inf_le_right) ≫
        IsCentredStep.slotMap
            (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))) d) t).ι ≫
      topMiddleReading hone d) := by
  obtain ⟨i₀, -⟩ := id hone
  have hB : memberwiseSub (π := baseMap 0 k (m + 2)) (HasBirthFormNear (Fin.last (m + 1))
      (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
        (fun g' _ h ↦ h.restrict g') ≤ _ :=
    formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass
  have hZ := isBirthSubpart_inf_newPart (d := d)
    (Q := IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2)))
        (isCentredStep_birthMiddle (p := Fin.last (m + 1))
          (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))) fun _ h ↦ h
  have hwait : (Γ₀.releaseChoice hrelease).RelabelMem :=
    (Γ₀.releaseChoice hrelease).relabelMem_of_isBirthSubpart hB hZ
      fun {_} D x ↦ Γ₀.share_releaseChoice_one hrelease D x
  obtain ⟨last', hreach', hτ⟩ := (Γ₀.releaseChoice hrelease).exists_movedTurnEnd hone hwait hmeet
    (fst _ _) (signedMarks G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i))
    (hreach.releaseWait Γ₀ hrelease hwait) u hu
    (fun {L} D ↦ ((IsCentredStep.middleSlot
        (isCentredStep_birthMiddle (p := Fin.last (m + 1))
          (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))) (topMeetBirths g s d)).app L (T.toSimplex D) :
      OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d).1)
    (fun w D ↦ CoordinateFactors.scaled_mem_inf_newPart (fun _ ↦ toSubmodule_baseGrass)
      (isOpenCondition_isPairClass _ _) (Nat.le_add_left 1 m) hB
          (isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))) (fun _ h ↦ h)
      (markedSub_mono fun h ↦ slopeCondition_le_filtrationCondition
        (slopeCondition_of_slopeMeet h i₀.2)) _ _ w D)
    (fun D γ h ↦ hZ.changePaths_mem hB _ γ h)
    (fun D ↦ (hend D).1) (fun D ↦ (hend D).2.2.1) (fun D ↦ (hend D).2.1)
    (fun D ↦ (hend D).2.2.2.1) fun D ↦ (hend D).2.2.2.2
  exact isWeakEquivalence_topMeetSlot_reading_of_starts hone G d T hreach' u hτ t

end TangleGeneral.Higher

end
