import Canon.TangleGeneral.Higher.Proofs.Meets.TopFirstCells
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMemberReading
import Canon.TangleGeneral.Higher.Proofs.Meets.UpperLeft

/-!
# The upper left boxes at the top axis of a meet

At the top axis configurations of births over squeezed planes have Morse patches on their upper
left boxes, as below it.  So such configurations in the middle of a meet, new on these boxes, are
read there by their scaled turns with the signs of their covectors, and their upper left boxes
attach the middle when these readings are weak equivalences.

## Main results

* `TangleGeneral.Higher.exists_isAttached_upperLeft_topFamily`: **the first cells of configurations
  at the top axis of a meet.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion cubeCell_le)
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsAttached OffBoundary slotPart pairIntervals)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape shapeMap corepToRepresentable)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

/-- **The first cells of configurations at the top axis attach the middle of a meet**: a family of
births over squeezed planes with moving marks in the middle of the meet, new on the upper left
boxes, whose scaled turns with their signs are a weak equivalence, when these read each slot by a
weak equivalence. -/
theorem exists_isAttached_upperLeft_topFamily (hone : ∃ i : s, g i = 1) {S : SSet.{0}}
    (E : MemberFamily k (m + 1) S)
    (hplaced : E.IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + m))))
      ((shape (cubeRegion (k + m))).ι ≫ corepToRepresentable _))
    (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
    (hsq : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      ∃ D : ExtSimplex L.unop.len → (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ),
        (E.member z).IsSqueezedBirth (Fin.last (m + 1)) (pairAxisProfile true fun _ ↦ 0) D ∧
          ∀ t, Injective (D t))
    (C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
      (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).toDiagram)
    (hC : C ≫ (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).ι =
      movingMark (k := k) (n := m + 2) (E.toTang (fun _ _ ↦ rfl) hplaced) μ)
    (hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      ¬ (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
        (((Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
            (tensorRight S) ≫
          movingMark (k := k) (n := m + 2) (E.toTang (fun _ _ ↦ rfl) hplaced) μ).app
            (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)))
    (hρ : ∀ hmem, Canon.IsWeakEquivalence (E.signedReadIn μ (g := fun i : s ↦ g i) hmem))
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
        (tensorRight S)) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight S) ≫ C)
      (Sub.homOfLE (markedPart_le_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))))) := by
  let x (L : SimplexCategoryᵒᵖ) :=
    ((upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))).app
      (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _))
  have e : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ((C.app _).app L (x L, u)).1 =
      ((movingMark (k := k) (n := m + 2) (E.toTang (fun _ _ ↦ rfl) hplaced) μ).app _).app L
        (x L, u) := fun L u ↦
    congrArg (fun f ↦ (f.app (op (cubeIndex (k + m + 2)))).app L (x L, u)) hC
  have hφ : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      (morseChartSub (baseMap 0 k (m + 2))
        (middleMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
        (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
          (((movingMark (k := k) (n := m + 2) (E.toTang (fun _ _ ↦ rfl) hplaced) μ).app _).app L
            (x L, u)) := fun L u ↦ by
    have hx := ((C.app _).app L (x L, u)).2
    rw [e L u] at hx
    obtain ⟨D, hD, hinj⟩ := hsq u
    have hmeet := hx.2.elim
      (fun h ↦ markedSub_mono slopeMeet_of_filtrationCondition _
        ((unmarked_newMarking (isGoodOffHorizontal_classCondition _ _)).le _ h))
      fun h ↦ h.2
    exact ⟨(markedSub_inter_iff _).2 ⟨hx.1, hmeet⟩, hx.2.imp_right fun hc ↦ ⟨hc.1, fun t ↦
      hD.hasMorsePatch_upperLeft t (hinj t) _⟩⟩
  have hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (t : ExtSimplex L.unop.len),
      (E.scaledTurns μ u t, E.covectorDets μ u t) ∈ signedTurns fun i : s ↦ g i :=
    fun {L} u t ↦ MemberFamily.signedTurns_mem E μ (A := signedTurns fun i : s ↦ g i)
      (isCentredStep_morseChartSub_meet (p := Fin.last (m + 1)) (g := g) (s := s)) (fun _ _ ↦ rfl)
      hplaced (fun z y hz ↦ signedTurnValue_mem hone id (fun h ↦ good_of_topMiddleMeet h)
        (PointMarking.onePointSub_le _) z y hz)
      (x L, u)
      ⟨hφ L u, fun h ↦ hnew L u ((unmarked_newMarking_filtrationCondition _).le _ h)⟩ t
  refine exists_isAttached_topMeetCell hone _ (fun L u ↦ ?_) (fun L u ↦ ?_)
    (E.signedReadIn μ hmem) (hρ hmem) (fun L u y t hy ↦ ?_) hr
  · rw [Category.assoc, hC]
    exact hφ L u
  · rw [Category.assoc, hC]
    exact hnew L u
  · refine congrArg turnWithSign (Subtype.ext ?_)
    suffices key : ∀ z,
        z = ((movingMark (k := k) (n := m + 2) (E.toTang (fun _ _ ↦ rfl) hplaced) μ).app _).app L
          (x L, u) →
        ∀ hy : (newMarking (baseMap 0 k (m + 2))
          (filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))).IsPoint
            z y t,
          (signedTurnValue _).value z ⟨(y, t), hy⟩ =
            (E.scaledTurns μ u t, E.covectorDets μ u t) from
      key _ (e L u) hy
    rintro _ rfl hy
    exact Prod.ext
      ((E.member u).meetTurnValue_movingValue (hplaced (x L) u)
        (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L u) ⟨(y, t), hy⟩)
      ((E.member u).signedTurnValue_movingValue_snd (hplaced (x L) u)
        (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L u) ⟨(y, t), hy⟩)

end TangleGeneral.Higher
