import Canon.TangleGeneral.Higher.Proofs.Birth.StepCover
import Canon.TangleGeneral.Higher.Proofs.Cover.Union
import Canon.TangleGeneral.Higher.Proofs.Meets.Local
import Canon.TangleGeneral.Higher.Proofs.Meets.Reading
import Canon.TangleGeneral.Higher.Proofs.Birth.Step

/-!
# The step of births in a meet

The meet of slope classes at the step of an axis lies between this step and the next one.  The
new points of its middle start at frames of the meet, so configurations whose
first cells attach the middle, whose long boxes are formed stars leaving to the earlier step and
whose starts are read by these turns make a step of pairs from the earlier step to the meet.

## Main definitions

* `TangleGeneral.Higher.meetMiddleReading`: the middle part of the births read by turns.

## Main results

* `TangleGeneral.Higher.filtrationCondition_of_slopeMeet`: a meet lies in the next step.
* `TangleGeneral.Higher.isPairAttached_birthStep_slopeMeet`: **the step of births in a meet.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsPairAttached)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot pathEnds IsAttached)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

/-- **A meet lies in the next step.** -/
theorem filtrationCondition_of_slopeMeet {k n j : ℕ}
    {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {s : Finset ℕ} (hs : s.Nonempty)
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {w : Mark k n} (h : (slopeMeet k n g j s).Good U e w) :
    (filtrationCondition k n (j + 1)).Good U e w :=
  hs.elim fun _ hi ↦ slopeCondition_le_filtrationCondition (slopeCondition_of_slopeMeet h hi)

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1)

include hone in
/-- The new points of the middle of a meet start at frames of the meet. -/
theorem mem_meetFrames_of_mem_birthMiddle {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).obj L)
    (x : (newMarking (baseMap 0 k (m + 2))
      (filtrationCondition k (m + 1) ((p : ℕ) + 1))).Point z)
    (hz : (birthMiddle p (isCentreCondition_mem
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).Mem z) :
    startDir (CapTurn.frames ((meetTurnValue _).value z x)) ∈
      meetFrames p fun i : s ↦ g i :=
  mem_meetFrames_meetTurnValue
    (G := (middleCondition k (m + 1) ((p : ℕ) + 1)).inter
      (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) rfl)
    hone (fun h ↦ h)
    (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩) z x
    ((markedSub_inter_iff z).2 ⟨hz.1, middleOneSub_le slopeMeet_of_filtrationCondition z hz⟩)

/-- **The middle part at the births of a meet read by turns** from frames of the meet. -/
def meetMiddleReading (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) :
    ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop
        {γ : CapTurn k (m + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i} :=
  SSet.Subcomplex.homOfLE inf_le_right ≫
    (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).readingIn
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) (meetTurnValue _)
      (fun z x hz ↦ mem_meetFrames_of_mem_birthMiddle hone z x hz) d

include hone

/-- **The step of births in a meet with the identity**, for configurations whose starts are read
by a weak equivalence in a reading of the middle part at the births, such as by turns from frames
of the meet. -/
theorem isPairAttached_birthStep_slopeMeet
    {S : SSet.{0}}
    (C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
      (birthMiddle p (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).toDiagram)
    {w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram}
    (hC : Functor.whiskerRight (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m)))
      (tensorRight S) ≫ C = w ≫ Sub.homOfLE (markedPart_le_birthMiddle (p := p)
        (isCentreCondition_mem (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))))
    (H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)))
    (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫ C ≫
        (birthMiddle p (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).ι)
    {w₀ : HigherCat.representableBoundary.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
      (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram}
    (hfirst : IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight S)) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight S) ≫ C)
      (Sub.homOfLE (markedPart_le_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))))
    (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem ((H.app (op (cubeIndex (k + m + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hfinish : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      (markedPart k (m + 1) ((p : ℕ) + 1)).Mem ((H.app (op (cubeIndex (k + m + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hmid : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      y ∉ (pathEnds S).obj l →
        ¬ (markedSub (middleCondition k (m + 1) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))).Mem
          ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (hform : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      (birthFormedSub (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))).Mem
          ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (hstar : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
        tensorRight (S ⊗ Δ[1])).obj d).obj l),
      ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down →
        (H.app d).app l z ∈ (memberwisePart IsStarMember d).obj l)
    {R : SSet.{0}}
    (r : ∀ d, ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶ R)
    (ρ : S ⟶ R)
    (hρ : Canon.IsWeakEquivalence ρ)
    (hreadStart : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S).obj d).obj l)
      (hz : ((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app d).app l z ∈
        (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
            (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
            IsStarMember d ⊓
          newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).mem_of_simplicial d).obj l),
      (r d).app l ⟨_, hz⟩ = ρ.app l z.2)
    (hA : ∀ d, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
            (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
            IsStarMember d ⊓ (markedPart k (m + 1) ((p : ℕ) + 1)).set d ≤
        birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))) IsStarMember d
        from inf_le_left)))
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
        r d)) :
    IsPairAttached w (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight S))
      (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight S))
      (Sub.homOfLE (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) ((p : ℕ) + 1))
        (Gs := fun i ↦ slopeCondition k (m + 1) (g i) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))
        (fun _ ↦ rfl) {s})) :=
  isPairAttached_birthStep (isCentreCondition_mem _)
    (middleOneSub_le slopeMeet_of_filtrationCondition)
    (isLocal_birthStepSub_slopeMeet (a₁ := hone.choose) (fun _ ↦ toSubmodule_baseGrass)
      hone.choose_spec)
    (fun σ hσ ↦ mem_middleOneSub_or_isStarMember (Nat.le_add_left 1 m)
      (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
      (fun h ↦ filtrationCondition_of_slopeMeet ⟨_, hone.choose.2⟩ h) σ hσ)
    C hC H hstart hfirst hlower hfinish hmid hform hstar r
    ρ hρ hreadStart hA hrZ

end TangleGeneral.Higher

end
