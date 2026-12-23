import Canon.TangleGeneral.Higher.Proofs.Meets.MovingCells
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetStep
import Canon.TangleGeneral.Higher.Proofs.Meets.TopUpperLeft
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigned

/-!
# The pairs of a meet at the top axis

At the top axis the configurations of births over parameters with a sign, moved by natural maps to
squeeze and marked with the sheared top marks of that sign carried along, attach pairs from the
earlier step to a meet with the identity as soon as they are formed, their scaled turns with signs
are those of the meet up to homotopy and the slots read in the same way are models of these.
Their old data are in the component of the old data with either sign.

## Main results

* `TangleGeneral.Higher.readsTimedRows_signedMarks`: the marks of either sign read the rows.
* `TangleGeneral.Higher.exists_isPairAttached_topMeet`: **the pairs of one meet at the top axis.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsPairAttached)
open TangleGeneral.Generation (OffBoundary newPart partSlot slotPart pairIntervals)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  {S : SSet.{0}} (G : InnerProduct (k + (m + 2)))
  (ι : S ⟶ (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0}))

/-- **The marks of either sign read the rows with times.** -/
theorem readsTimedRows_signedMarks {L : SimplexCategoryᵒᵖ} (z : (withSign S).obj L)
    (t : ExtSimplex L.unop.len) : ReadsTimedRows (Fin.last (m + 1))
      ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from (signedMarks G ι).app L z) t) :=
  readsTimedRows_topCovectors (b := z.2) rfl

variable
  (A : ∀ {L : SimplexCategoryᵒᵖ}, (withSign S).obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : (withSign S).obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : (withSign S).obj L) y,
    ∃ δ, IsRowPositive (Fin.last (m + 1)) (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : (withSign S).obj L)
    (t : ExtSimplex L'.unop.len),
    A ((withSign S).map φ z) t.1 = A z (ExtSimplex.map φ.unop.toOrderHom t).1)
  (η : withSign S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (m + 2)) → ℝ))

/-- **The pairs of a meet with the identity at the top axis**, from forms and readings. -/
theorem exists_isPairAttached_topMeet (hone : ∃ i : s, g i = 1)
    (hform : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (withSign S)).obj K).obj L),
      (memberwiseSub (π := baseMap 0 k (m + 2))
        (HasBirthFormNear (Fin.last (m + 1))
          (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
          (fun g' _ h ↦ h.restrict g')).Mem
            (((movedConfiguration A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η).app K).app L
              z))
    (hformBend : ∀ (L : SimplexCategoryᵒᵖ) (y : (withSign S ⊗ Δ[1] : SSet.{0}).obj L),
      (memberwiseSub (π := baseMap 0 k (m + 2))
        (HasBirthFormNear (Fin.last (m + 1))
          (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
          (fun g' _ h ↦ h.restrict g')).Mem
            (((movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η).app
              (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)))
    (hle : cubeOld (k + m) ≤ cubeRegion (k + m))
    (hρ : ∀ hmem, Canon.IsWeakEquivalence
      ((movedPairFamily (fst S _ ≫ ι) A hA hpos hAmap).signedReadIn
        (movedMarks A hA hpos hAmap (signedMarks G ι) η) (g := fun i : s ↦ g i) hmem))
    (hr : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K),
      Canon.IsWeakEquivalence
        ((slotPart (isCentredStep_morseChartSub_meet (p := Fin.last (m + 1)) (g := g)
            (s := s)).mem_of_simplicial
          (isCentredStep_morseChartSub_meet (p := Fin.last (m + 1)) (g := g)
            (s := s)).slotMap t).ι ≫
          meetSignedReading (G := middleMeet k (m + 1) g
              (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (g := fun i : s ↦ g i) hone id (fun h ↦ good_of_topMiddleMeet h)
            (PointMarking.onePointSub_le _)
            (isCentredStep_morseChartSub_meet (p := Fin.last (m + 1)) (g := g) (s := s)) K))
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
    ∃ w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight (withSign S) ⟶
        (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).toDiagram,
      IsPairAttached w
        (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight (withSign S)))
        (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight (withSign S)))
        (Sub.homOfLE (markedSub_le_joinMeet
          (G₀ := filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i)
            (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {s})) ∧
      SSet.π₀.mk (mapSpace.ofHom w) = SSet.π₀.mk (mapSpace.ofHom (signedOldCells G ι hle)) := by
  have hμ : ReadsModels (fst S _ ≫ ι) (signedMarks G ι) := readsModels_signedMarks G ι
  have hμ' : ∀ {L : SimplexCategoryᵒᵖ} (z : (withSign S).obj L) (t : ExtSimplex L.unop.len),
      ReadsTimedRows (Fin.last (m + 1))
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from (signedMarks G ι).app L z) t) :=
    fun z t ↦ readsTimedRows_signedMarks G ι z t
  obtain ⟨w₀, hfirst⟩ := exists_isAttached_upperLeft_topFamily hone
    (movedPairFamily (fst S _ ≫ ι) A hA hpos hAmap)
    (isPlacedOver_movedPairFamily_region A hA hpos hAmap (fst S _ ≫ ι))
    (movedMarks A hA hpos hAmap (signedMarks G ι) η)
    (fun z ↦ ⟨_, isSqueezedBirth_movedPair (fst S _ ≫ ι) A hA hpos z
        (fun _ ↦ ⟨zero_le_one, le_rfl⟩) contDiff_const,
      fun t ↦ injective_of_horizontalIncl (((pairFamily (fst S _ ≫ ι) true).member z).turn_zero t ▸
        ((pairFamily (fst S _ ≫ ι) true).member z).injective_turn (t, 0))⟩)
    (movedCells A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η hμ hμ' hform)
    (movedCells_ι A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η hμ hμ' hform)
    (not_mem_movedConfiguration_upperLeft A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η)
    hρ hr
  refine ⟨_, isPairAttached_slopeMeet_of_topMoving hone _
      (movedCells_old A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η hμ hμ' hform)
      (movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η)
      (cellPathEnd_movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η hμ hμ' hform)
      hfirst
      (not_mem_movedBend_start A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η)
      (movedBend_mem_finish A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η)
      (not_mem_movedBend_middle A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η)
      (fun L y ↦ ⟨hformBend L y,
        formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ (hformBend L y)⟩)
      (fun d {_} z hz ↦
        movedBend_mem_star A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η d z hz)
      (movedPairFamily (fst S _ ≫ ι) A hA hpos hAmap)
      (movedMarks A hA hpos hAmap (signedMarks G ι) η) pairIntervals_spatial
      (isPlacedOver_movedPairFamily_region A hA hpos hAmap (fst S _ ≫ ι))
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) ?_ hρ hrZ,
    π₀_mk_movedOldCells_shearedMarks A hA hpos hAmap (signedMarks G ι) (fst S _ ≫ ι) hle hμ η⟩
  exact cellPathEnd_movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η hμ hμ' hform

end TangleGeneral.Higher
