import Canon.TangleGeneral.Higher.Proofs.Meets.TopAligned
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetPairs
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMovedFormed
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadEquivalence
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMemberReading
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSlotEquivalence
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSqueezedSign

/-!
# The pairs of the meets at the top axis from the middle readings

Over the parameters of a meet at the top axis with a sign the chosen maps move the configurations
of births with the top marks of that sign; the moved configurations and long boxes are formed.
They read their turns with signs by a weak equivalence and the slots of the meet are models of
these readings, so the meets have aligned pairs restricted from the old data with either sign as
soon as the slots of the middle part at the births are models too.

## Main definitions

* `TangleGeneral.Higher.topMeetFamily`: **the moved configurations with a sign.**
* `TangleGeneral.Higher.topMeetMarks`: their marks.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_signedReadIn_topMeet`: **they read all signed turns.**
* `TangleGeneral.Higher.movedConfiguration_topMeet_mem_formed`, `movedBend_topMeet_mem_formed`:
  **the moved configurations and long boxes are formed.**
* `TangleGeneral.Higher.exists_isPairAttached_topMeet_of_middle`: **the pairs of one meet.**
* `TangleGeneral.Higher.hasAlignedPairs_signedOldCells_of_middle`: **aligned pairs at the top.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le_long cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsPairAttached)
open TangleGeneral.Generation (OffBoundary newPart partSlot slotPart)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (G : InnerProduct (k + (m + 2))) (hone : ∃ a, g a = 1)

/-- **The weights over the parameters of a meet with a sign.** -/
abbrev topMeetWeights : withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (m + 2)) → ℝ) :=
  fst _ _ ≫ meetWeights hone

/-- **The moved configurations over the parameters of a meet with a sign.** -/
abbrev topMeetFamily :
    MemberFamily k (m + 1) (withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})) :=
  movedPairFamily (fst _ _ ≫ meetInclusion (Fin.last (m + 1)) g)
    (fun z ↦ meetValue hone z.1) (fun z ↦ contDiff_meetValue hone z.1)
    (fun z ↦ exists_isRowPositive_meetValue hone z.1) fun φ z s ↦ meetValue_map hone z.1 φ s

/-- **Their marks**: the top marks of the sign, sheared and carried along. -/
abbrev topMeetMarks : withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)) :=
  movedMarks (fun z ↦ meetValue hone z.1) (fun z ↦ contDiff_meetValue hone z.1)
    (fun z ↦ exists_isRowPositive_meetValue hone z.1) (fun φ z s ↦ meetValue_map hone z.1 φ s)
    (signedMarks G (meetInclusion (Fin.last (m + 1)) g)) (topMeetWeights hone)

/-- The weights of the marks are those of the squeeze. -/
theorem topMeetWeights_apply {L : SimplexCategoryᵒᵖ}
    (z : (withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})).obj L)
    (t : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Fin (k + (m + 2)) → ℝ) from
      (topMeetWeights hone).app L z) t =
      squeezeWeights (Fin.last (m + 1)) (meetValue hone z.1 t.1) := by
  rw [meetValue_eq]
  rfl

/-- The marks are the squeezed marks. -/
theorem topMeetMarks_apply {L : SimplexCategoryᵒᵖ}
    (z : (withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})).obj L)
    (t : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from (topMeetMarks G hone).app L z) t =
      squeezeMark (Fin.last (m + 1)) (meetValue hone z.1 t.1)
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
          (signedMarks G (meetInclusion (Fin.last (m + 1)) g)).app L z) t) :=
  movedMarks_apply (S := withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}))
    (fun z ↦ meetValue hone z.1) (fun z ↦ contDiff_meetValue hone z.1)
    (fun z ↦ exists_isRowPositive_meetValue hone z.1) (fun φ z t ↦ meetValue_map hone z.1 φ t)
    _ _ (topMeetWeights_apply hone) z t

/-- The bound of the cone is not negative. -/
theorem meetConeBound_nonneg : 0 ≤ meetConeBound := by norm_num [meetConeBound]

/-- The shifted slopes of the chosen maps pair positively near the rows. -/
theorem isPositiveNearRows_meetValue {L : SimplexCategoryᵒᵖ}
    (z : (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).obj L) (t : ExtSimplex L.unop.len) (i : ι) :
    IsPositiveNearRows (Fin.last (m + 1)) (shiftedSlope (g i) (meetValue hone z t.1))
      meetConeBound := by
  rw [meetValue_eq]
  exact (meetMap_spec hone (smoothPoint z t).2).2.2 i

/-- **The moved configurations read their turns with signs by a weak equivalence.** -/
theorem isWeakEquivalence_signedReadIn_topMeet
    (hmem : ∀ {L : SimplexCategoryᵒᵖ}
      (u : (withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})).obj L)
      (t : ExtSimplex L.unop.len),
      ((topMeetFamily hone).scaledTurns (topMeetMarks G hone) u t,
        (topMeetFamily hone).covectorDets (topMeetMarks G hone) u t) ∈ signedTurns g) :
    Canon.IsWeakEquivalence
      ((topMeetFamily hone).signedReadIn (topMeetMarks G hone) hmem) := by
  refine MemberFamily.isWeakEquivalence_signedReadIn _ _ hmem
    (isWeakEquivalence_scaledRead hone) (fun {L} u t ↦ ?_) fun {L} u t ↦
      chirality_mul_covectorDets_movedPairFamily_pos
        (S := withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}))
        (fst _ _ ≫ meetInclusion (Fin.last (m + 1)) g) (fun z ↦ meetValue hone z.1)
        (fun z ↦ contDiff_meetValue hone z.1)
        (fun z ↦ exists_isRowPositive_meetValue hone z.1)
        (fun φ z t ↦ meetValue_map hone z.1 φ t) _ u t
        (topMarks_app_fst G u.2 (meetInclusion (Fin.last (m + 1)) g) true (fun _ _ ↦ 0)
          (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) u.1 t)
        (topMeetMarks_apply G hone u t)
  show normalTurn (((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
      (topMeetMarks G hone).app L u) t).2.2,
      CapFrames.plane (((topMeetFamily hone).member u).turnFrames t)) =
    (scaledRead hone (smoothPoint u.1 t)).1
  rw [topMeetMarks_apply]
  refine Eq.trans ?_ (normalTurn_meetPairFamily hone u.1 t)
  refine congrArg₂ (fun a b ↦ normalTurn (a, b)) ?_ rfl
  rw [meetValue_eq]
  simp [squeezeMark, markTwistAction, Mark.pushMatrix, shearRowMark]
  rfl

variable {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

/-- **The moved configurations over a meet with a sign are formed.** -/
theorem movedConfiguration_topMeet_mem_formed (hone : ∃ i : s, g i = 1)
    {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (withSign
      (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))).obj K).obj L) :
    (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
        (fun g' _ h ↦ h.restrict g')).Mem
          (((movedConfiguration
            (S := withSign (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))
            (fun z ↦ meetValue hone z.1)
            (fun z ↦ contDiff_meetValue hone z.1)
            (fun z ↦ exists_isRowPositive_meetValue hone z.1)
            (fun φ z t ↦ meetValue_map hone z.1 φ t)
            (fst _ _ ≫ meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)
            (signedMarks G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i))
            (topMeetWeights hone)).app K).app L z) :=
  movedConfiguration_mem_formed_top _ _ _ _ _ _ _ (readsModels_signedMarks G _)
    (readsTimedRows_signedMarks G _) (fun _ _ ↦ rfl) (topMeetWeights_apply hone)
    meetConeBound_nonneg (fun z t i ↦ isPositiveNearRows_meetValue hone z.1 t i) z

/-- **So are their long boxes.** -/
theorem movedBend_topMeet_mem_formed (hone : ∃ i : s, g i = 1) (L : SimplexCategoryᵒᵖ)
    (y : (withSign (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}) ⊗ Δ[1] :
      SSet.{0}).obj L) :
    (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
        (fun g' _ h ↦ h.restrict g')).Mem
          (((movedBend
            (S := withSign (meetFrameSet (Fin.last (m + 1)) fun i : s ↦ g i : SSet.{0}))
            (fun z ↦ meetValue hone z.1) (fun z ↦ contDiff_meetValue hone z.1)
            (fun z ↦ exists_isRowPositive_meetValue hone z.1)
            (fun φ z t ↦ meetValue_map hone z.1 φ t)
            (fst _ _ ≫ meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)
            (signedMarks G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i))
            (topMeetWeights hone)).app (op (cubeIndex (k + m + 2)))).app L
              (ULift.up (𝟙 _), y)) :=
  (movedBend_mem_birthFormed_top _ _ _ _ _ _ _ (readsModels_signedMarks G _)
    (readsTimedRows_signedMarks G _) (fun _ _ ↦ rfl) (topMeetWeights_apply hone)
    meetConeBound_nonneg (fun z t i ↦ isPositiveNearRows_meetValue hone z.1 t i) L y).1

/-- **The pairs of one meet with the identity at the top axis**, from the middle readings. -/
theorem exists_isPairAttached_topMeet_of_middle (hone : ∃ i : s, g i = 1)
    (hle : cubeOld (k + m) ≤ cubeRegion (k + m))
    (hrZ : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d),
      Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
          (show birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
                (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
                (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))) IsStarMember d ⊓
              newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
                (isCentreCondition_mem (markedSub
                  (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                    (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
            newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))).mem_of_simplicial d
            from inf_le_right) ≫
          (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
        topMiddleReading hone d)) :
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
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i)
            (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {s})) ∧
      SSet.π₀.mk (mapSpace.ofHom w) = SSet.π₀.mk (mapSpace.ofHom
        (signedOldCells G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i) hle)) := by
  exact exists_isPairAttached_topMeet G (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)
    (fun z ↦ meetValue hone z.1)
    (fun z ↦ contDiff_meetValue hone z.1)
    (fun z ↦ exists_isRowPositive_meetValue hone z.1)
    (fun φ z t ↦ meetValue_map hone z.1 φ t) (topMeetWeights hone) hone
    (fun z ↦ movedConfiguration_topMeet_mem_formed G hone z)
    (movedBend_topMeet_mem_formed G hone)
    hle (isWeakEquivalence_signedReadIn_topMeet G hone)
    (fun _ t ↦ isWeakEquivalence_slotSignedReading t hone) hrZ

/-- **The meets with the identity at the top axis have aligned pairs** restricted from the old
data with either sign, as soon as the middle slots at the births are models of their readings. -/
theorem hasAlignedPairs_signedOldCells_of_middle
    (hle : cubeOld (k + m) ≤ cubeRegion (k + m))
    (hrZ : ∀ (g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ) (s : Finset ℕ)
      (hone : ∃ i : s, g i = 1), (∀ i, 0 < (g i).det) →
      ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d),
      Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
          (show birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
                (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
                (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))) IsStarMember d ⊓
              newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
                (isCentreCondition_mem (markedSub
                  (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                    (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
            newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))).mem_of_simplicial d
            from inf_le_right) ≫
          (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
        topMiddleReading hone d)) :
    HasAlignedPairs (signedOldCells G
      (𝟙 (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0})) hle) :=
  hasAlignedPairs_signedOldCells G hle fun g hg s hone ↦
    exists_isPairAttached_topMeet_of_middle G hone hle (hrZ g s hone hg)

end TangleGeneral.Higher
