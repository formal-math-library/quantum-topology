import Canon.TangleGeneral.Higher.Proofs.Meets.Cells
import Canon.TangleGeneral.Higher.Proofs.Meets.FirstCells
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath
import Canon.TangleGeneral.Higher.Proofs.Meets.StartReading
import Canon.TangleGeneral.Higher.Proofs.Meets.MorsePatch
import Canon.TangleGeneral.Higher.Proofs.Pairs.UpperChart

/-!
# The first cells of the moved configurations of a meet

On the upper left box the profile of the births is that of a concave function, so configurations
of births over squeezed planes have aligned Morse patches there.  So, with values in the middle of
the step in a meet, the upper left boxes of the moved configurations lie in its class of Morse
charts and are read by their scaled turns: they attach the middle when these turns and those of
each slot are weak equivalences.

## Main results

* `TangleGeneral.Higher.Member.IsSqueezedBirth.hasMorsePatch_upperLeft`: the patches on the box.
* `TangleGeneral.Higher.exists_isAttached_upperLeft_meetPairFamily`: **the first cells of a meet.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open CobordismLow.Local (upperLeftVertices)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion cubeCell_le
  prefixGrid_cubeBox_last)
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsAttached OffBoundary slotPart pairIntervals)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape shapeMap corepToRepresentable)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}

/-- **On the upper left box births over squeezed planes have Morse patches** of the index after
the axis. -/
theorem Member.IsSqueezedBirth.hasMorsePatch_upperLeft {L : SimplexCategoryᵒᵖ}
    {M : Member k (m + 1) L.unop.len}
    {D : ExtSimplex L.unop.len → (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    (h : M.IsSqueezedBirth p (pairAxisProfile true fun _ ↦ 0) D)
    (s : ExtSimplex L.unop.len) (hD : Injective (D s)) (B : Set (Fin (k + (m + 1 + 1)) → ℝ)) :
    let z := ((upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))).app
      (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _))
    HasMorsePatchOn ((p : ℕ) + 1) (timesSlice (M.sheet.tangle
      (h.isPlaced_sheet (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals (l := L.unop.len) z.1.unop z.2))).M s) B := by
  intro z
  refine h.hasMorsePatchOn_of_concave s hD _ CobordismLow.Sites.contDiff_cellProfile
    (fun X ↦ by
      have e := CobordismLow.Sites.isConcave_cellProfile X
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at e)
    (fun X _ hX ↦ ?_) B
  have h₀ := (prefixGrid_cubeBox_last (CobordismLow.Sites.pairGrid PUnit.{1}) upperLeftVertices
    (k + m) (Fin.last (k + m)).castSucc 0 rfl 1).2
  have hX' : X ≤ -1 / 64 := (hX.trans_eq ((DFunLike.congr_fun h₀ PUnit.unit).trans rfl)).le
  simpa [pairAxisProfile, Generation.chirality] using
    (CobordismLow.Sites.eqOn_cellProfile hX').symm

variable {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ i : s, g i = 1)
  (μ : (meetFrameSet p fun i : s ↦ g i : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))

include hp

/-- **The first cells of a meet attach its middle**: configurations moved by the chosen paths,
with any marks which put them in the middle, read by their scaled turns by a weak equivalence,
when these read each slot by a weak equivalence. -/
theorem exists_isAttached_upperLeft_meetPairFamily
    (C : (shape (cubeRegion (k + m))).toDiagram ⋙
        tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0}) ⟶
      (birthMiddle p (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).toDiagram)
    (hC : C ≫ (birthMiddle p (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).ι =
      movingMark (k := k) (n := m + 2) ((meetPairFamily p hone).toTang (fun _ _ ↦ rfl)
        (isPlacedOver_meetPairFamily hone)) μ)
    (hρ : ∀ hmem, Canon.IsWeakEquivalence ((meetPairFamily p hone).scaledReadIn μ
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) hmem))
    (hr : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K),
      Canon.IsWeakEquivalence
        ((slotPart (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial
          (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).slotMap t).ι ≫
          meetTurnReading (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s)
            (g := fun i : s ↦ g i) hone id
            (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
            (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s))
            (PointMarking.onePointSub_le _) K)) :
    ∃ w₀, IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0}))) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0})) ≫ C)
      (Sub.homOfLE (markedPart_le_birthMiddle (p := p) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))) := by
  let T := Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
    (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0})) ≫
      movingMark (k := k) (n := m + 2) ((meetPairFamily p hone).toTang (fun _ _ ↦ rfl)
        (isPlacedOver_meetPairFamily hone)) μ
  have hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : (meetFrameSet p fun i : s ↦ g i : SSet.{0}).obj L),
      ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
        ((T.app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) := fun L u ↦
    not_mem_linearImage_upperLeft (u := fun _ _ ↦ 1)
      (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (hc := fun _ ↦ contDiff_const)
      (humap := fun _ _ _ ↦ rfl) (fun z ↦ isFlatBirth_pairFamily _ true z)
      (isPlacedOver_meetPairFamily hone) μ u (isSqueezedBirth_meetPairFamily hone u)
  have hmid : ∀ (L : SimplexCategoryᵒᵖ) (u : (meetFrameSet p fun i : s ↦ g i : SSet.{0}).obj L),
      (birthMiddle p (isCentreCondition_mem (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))).Mem
          ((T.app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) := fun L u ↦ by
    rw [show T = (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
      (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0})) ≫ C) ≫ Sub.ι _ by
        rw [Category.assoc, hC]]
    exact (((Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
      (tensorRight (meetFrameSet p fun i : s ↦ g i : SSet.{0})) ≫ C).app _).app L _).2
  have hmem := fun {L : SimplexCategoryᵒᵖ} (u : (meetFrameSet p fun i : s ↦ g i : SSet.{0}).obj L)
      (t : ExtSimplex L.unop.len) ↦
    scaledTurns_mem_meetFrames hone (meetPairFamily p hone) μ (fun _ _ ↦ rfl)
      (isPlacedOver_meetPairFamily hone)
      (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))) (T := T) rfl hmid hnew u t
  refine exists_isAttached_meetCell hone _ (fun L u ↦ ?_) (fun L u ↦ ?_)
    ((meetPairFamily p hone).scaledReadIn μ
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) hmem)
    (hρ hmem) (fun L u y t hy ↦ ?_) hr
  · rw [Category.assoc, hC]
    let x := ((upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))).app
      (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _))
    have hx := ((C.app _).app L (x, u)).2
    have e := congrArg (fun f ↦ (f.app (op (cubeIndex (k + m + 2)))).app L (x, u)) hC
    change ((C.app _).app L (x, u)).1 = _ at e
    rw [e] at hx
    have hmeet := hx.2.elim
      (fun h ↦ markedSub_mono slopeMeet_of_filtrationCondition _
        ((unmarked_newMarking (isGoodOffHorizontal_classCondition _ _)).le _ h))
      fun h ↦ h.2
    exact ⟨(markedSub_inter_iff _).2 ⟨hx.1, hmeet⟩, hx.2.imp_right fun hc ↦ ⟨hc.1, fun t ↦
      (isSqueezedBirth_meetPairFamily hone u).hasMorsePatch_upperLeft t
        (injective_of_horizontalIncl (((pairFamily (meetInclusion p fun i : s ↦ g i) true).member
          u).turn_zero t ▸ ((pairFamily (meetInclusion p fun i : s ↦ g i) true).member
            u).injective_turn (t, 0))) _⟩⟩
  · rw [Category.assoc, hC]
    exact hnew L u
  · let x := ((upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))).app
      (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _))
    suffices key : ∀ z, z = ((movingMark (k := k) (n := m + 2) ((meetPairFamily p hone).toTang
        (fun _ _ ↦ rfl) (isPlacedOver_meetPairFamily hone)) μ).app _).app L (x, u) →
        ∀ hy : (newMarking (baseMap 0 k (m + 2))
          (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsPoint z y t,
          (meetTurnValue _).value z ⟨(y, t), hy⟩ = (meetPairFamily p hone).scaledTurns μ u t from
      key _ (congrArg (fun f ↦ (f.app (op (cubeIndex (k + m + 2)))).app L (x, u)) hC) hy
    rintro _ rfl hy
    exact ((meetPairFamily p hone).member u).meetTurnValue_movingValue
      (isPlacedOver_meetPairFamily hone x u)
      (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L u) ⟨(y, t), hy⟩

/-- **The first cells of the configurations of a meet with the squeezed marks attach its middle**,
when their scaled turns and those of each slot are weak equivalences. -/
theorem exists_isAttached_upperLeft_meetCells {v : Mark k (m + 1)} (hv : ReadsRows p v)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (hform : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (((shape (cubeRegion (k + m))).toDiagram ⋙
        tensorRight (meetParameters p g s)).obj K).obj L),
      (memberwiseSub (π := baseMap 0 k (m + 2))
        (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) p))
          (fun g' _ h ↦ h.restrict g')).Mem (((meetConfiguration hone v).app K).app L z))
    (hρ : ∀ hmem, Canon.IsWeakEquivalence ((meetPairFamily p hone).scaledReadIn
      (meetMarks hone v)
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) hmem))
    (hr : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K),
      Canon.IsWeakEquivalence
        ((slotPart (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial
          (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).slotMap t).ι ≫
          meetTurnReading (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s)
            (g := fun i : s ↦ g i) hone id
            (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
            (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s))
            (PointMarking.onePointSub_le _) K)) :
    ∃ w₀, IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight (meetParameters p g s))) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight (meetParameters p g s)) ≫ meetCells hp hone hv hlast hform)
      (Sub.homOfLE (markedPart_le_birthMiddle (p := p) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))) :=
  exists_isAttached_upperLeft_meetPairFamily hp hone (meetMarks hone v)
    (meetCells hp hone hv hlast hform) (meetCells_ι hp hone hv hlast hform) hρ hr

end TangleGeneral.Higher
