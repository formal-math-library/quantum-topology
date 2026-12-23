import Canon.TangleGeneral.Higher.Proofs.Meets.FirstCells
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignedReading

/-!
# The first cells at the top axis of a meet

At the top axis the tangles with Morse charts in a meet are read by the turns from its frames with
the signs of their covectors.  So a cell of such tangles which is read so by a weak equivalence
attaches the middle when these readings of the slots are weak equivalences.

## Main results

* `TangleGeneral.Higher.exists_isAttached_topMeetCell`: **the first cells at the top attach the
  middle.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (IsAttached OffBoundary slotPart)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

/-- A class inside the middle of a meet at the top has the slopes of all its matrices. -/
theorem good_of_topMiddleMeet {U : Set (Canon.Bordism.Ambient (k + (m + 2)))}
    {e : Canon.Bordism.Ambient (k + (m + 2))} {w : Mark k (m + 1)}
    (h : (middleMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s).Good U e w) :
    (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Good U e w ∧
      ∀ i : s, (slopeCondition k (m + 1) (g i)
        (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Good U e w :=
  ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩

/-- **The first cells at the top axis attach the middle at a meet**: a cell of tangles with Morse
charts in the meet, new at the cell, whose turns with signs at the new points are given by a weak
equivalence, when these read each slot by a weak equivalence. -/
theorem exists_isAttached_topMeetCell (hone : ∃ i : s, g i = 1) {T : SSet.{0}}
    (φ : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight T ⟶
      (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).toDiagram)
    (hφ : ∀ (L : SimplexCategoryᵒᵖ) (u : T.obj L),
      (morseChartSub (baseMap 0 k (m + 2))
        (middleMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
        (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
          (((φ ≫ (birthMiddle (Fin.last (m + 1)) _).ι).app
            (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)))
    (hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : T.obj L),
      ¬ (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
        (((φ ≫ (birthMiddle (Fin.last (m + 1)) _).ι).app (op (cubeIndex (k + m + 2)))).app L
          (ULift.up (𝟙 _), u)))
    (ρ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      ({γ : CapTurn k (m + 1) // startDir (CapTurn.frames γ) ∈
        meetFrames (Fin.last (m + 1)) fun i : s ↦ g i} × Bool))
    (hρ : Canon.IsWeakEquivalence ρ)
    (hval : ∀ (L : SimplexCategoryᵒᵖ) (u : T.obj L) y (t : ExtSimplex L.unop.len)
      (hy : (newMarking (baseMap 0 k (m + 2))
        (filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))).IsPoint
          (((φ ≫ (birthMiddle (Fin.last (m + 1)) _).ι).app
            (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) y t),
      turnWithSign ⟨(signedTurnValue _).value _ ⟨(y, t), hy⟩,
        signedTurnValue_mem hone id (fun h ↦ good_of_topMiddleMeet h)
          (PointMarking.onePointSub_le _) _ _ (hφ L u)⟩ =
        (show C(ExtSimplex L.unop.len, {γ : CapTurn k (m + 1) // startDir (CapTurn.frames γ) ∈
          meetFrames (Fin.last (m + 1)) fun i : s ↦ g i} × Bool) from ρ.app L u) t)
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
            (isCentredStep_morseChartSub_meet (p := Fin.last (m + 1)) (g := g) (s := s)) K)) :
    ∃ w₀, IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight T)) w₀ φ
      (Sub.homOfLE (markedPart_le_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))))) :=
  exists_isAttached_meetCell_of_reading hone φ hφ hnew ρ hρ _ (fun {_ _} z hz ↦
    ContinuousMap.ext fun t ↦
      isCentredStep_morseChartSub_meet.readingIn_eq_of_cell (signedTurnValue _) (fun z x hz ↦
          signedTurnValue_mem hone id (fun h ↦ good_of_topMiddleMeet h)
            (PointMarking.onePointSub_le _) z x hz)
        (cellIndex_eq_cubeIndex (k + m + 2)) (φ ≫ (birthMiddle (Fin.last (m + 1)) _).ι) hφ
        (fun L u hu ↦ hnew L u ((unmarked_newMarking_filtrationCondition _).le _ hu))
        turnWithSign
        (fun L u t ↦ (show C(ExtSimplex L.unop.len, {γ : CapTurn k (m + 1) //
          startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (m + 1)) fun i : s ↦ g i} × Bool) from
            ρ.app L u) t) hval z hz t) hr

end TangleGeneral.Higher
