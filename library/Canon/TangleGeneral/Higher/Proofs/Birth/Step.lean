import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal
import Canon.TangleGeneral.Higher.Proofs.Pairs.Instance

/-!
# The steps of births

For an axis `p` the middle of the step after the index `p + 1` consists of the marked tangles
with one new point, a Morse point of that index.  Let a class `B` over it be, locally, the middle
with the tangles all whose members have the form of a birth.  Configurations whose first cells
attach the middle, whose starts are read at their new points, and whose long cells are formed and
stars off the boundary and end without new points, make a step of pairs from the earlier step to
`B`.

## Main definitions

* `TangleGeneral.Higher.birthMiddle p hP`: the middle of the step.

## Main results

* `TangleGeneral.Higher.markedPart_le_birthMiddle`: the earlier step lies in the middle.
* `TangleGeneral.Higher.isPairAttached_birthStep`: **the step of births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsLocal IsPairAttached)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot pathEnds IsAttached)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L → Prop}
  (hP : (newMarking (baseMap 0 k (m + 2))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P)

variable (p) in
/-- **The middle of the step of the births of an axis**: the earlier step and the tangles with
one new point, allowed in the middle, with a property. -/
abbrev birthMiddle : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))) :=
  oneNewSub (baseMap 0 k (m + 2)) (middleCondition k (m + 1) ((p : ℕ) + 1)) hP

/-- The middle is a centred step over the earlier one. -/
theorem isCentredStep_birthMiddle :
    IsCentredStep (newMarking (baseMap 0 k (m + 2))
      (filtrationCondition k (m + 1) ((p : ℕ) + 1))) (birthMiddle p hP) :=
  isCentredStep_oneNewSub (isGoodOffHorizontal_classCondition _ _)
    good_middleCondition_of_filtrationCondition hP

/-- **The earlier step lies in the middle.** -/
theorem markedPart_le_birthMiddle : markedPart k (m + 1) ((p : ℕ) + 1) ≤ birthMiddle p hP :=
  (unmarked_newMarking_filtrationCondition _).ge.trans (isCentredStep_birthMiddle hP).le

/-- **The step of births.**  Over a class `B` which holds the middle and locally consists of it
and the formed tangles, configurations whose first cells attach the middle and whose long cells
are formed and stars off the boundary and leave to the earlier step make a step of pairs, when the
formed tangles which are not all stars are middle, the old part of the births includes by a weak
equivalence and its middle part is read slot by slot, as are the starts. -/
theorem isPairAttached_birthStep
    {Q : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
    {B : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1)))}
    {St : ∀ {K : Fin (k + (m + 2)) → ℕ},
      TangMember (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))) K → Prop}
    (hUB : birthMiddle p hP ≤ B)
    (hloc : IsLocal (Sub.homOfLE
      (birthStepSub_le (p := p) (Q := Q) (le_refl B) hUB)))
    (hcov : ∀ {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).obj L),
      (birthFormedSub (baseMap 0 k (m + 2)) p Q B).Mem σ →
        (birthMiddle p hP).Mem σ ∨ σ ∈ (memberwisePart St d).obj L)
    {S : SSet.{0}}
    (C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶ (birthMiddle p hP).toDiagram)
    {w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram}
    (hC : Functor.whiskerRight (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m)))
      (tensorRight S) ≫ C = w ≫ Sub.homOfLE (markedPart_le_birthMiddle hP))
    (H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)))
    (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫ C ≫
        (birthMiddle p hP).ι)
    {w₀ : HigherCat.representableBoundary.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
      (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram}
    (hfirst : IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight S)) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight S) ≫ C) (Sub.homOfLE (markedPart_le_birthMiddle hP)))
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
      (birthFormedSub (baseMap 0 k (m + 2)) p Q B).Mem
        ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (hstar : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
        tensorRight (S ⊗ Δ[1])).obj d).obj l),
      ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down →
        (H.app d).app l z ∈ (memberwisePart St d).obj l)
    {R : SSet.{0}}
    (r : ∀ d, ((birthPart (baseMap 0 k (m + 2)) p Q B St d ⊓
      newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶ R)
    (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (hreadStart : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S).obj d).obj l)
      (hz : ((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app d).app l z ∈
        (birthPart (baseMap 0 k (m + 2)) p Q B St d ⊓
          newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d).obj l),
      (r d).app l ⟨_, hz⟩ = ρ.app l z.2)
    (hA : ∀ d, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show birthPart (baseMap 0 k (m + 2)) p Q B St d ⊓
          (markedPart k (m + 1) ((p : ℕ) + 1)).set d ≤
        birthPart (baseMap 0 k (m + 2)) p Q B St d from inf_le_left)))
    (hrZ : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d),
      Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
          (show birthPart (baseMap 0 k (m + 2)) p Q B St d ⊓
              newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d ≤
            newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d from inf_le_right) ≫
          (isCentredStep_birthMiddle hP).slotMap d) t).ι ≫ r d)) :
    IsPairAttached w (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight S))
      (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight S))
      (Sub.homOfLE ((markedPart_le_birthMiddle hP).trans hUB)) :=
  isPairAttached_oneNewSub (isGoodOffHorizontal_classCondition _ _)
    (isGoodOffHorizontal_classCondition _ _) good_middleCondition_of_filtrationCondition hP
    (markedPart_le_birthMiddle hP) le_birthStepSub (birthStepSub_le le_rfl hUB) hloc C hC H hstart
    hfirst hlower hfinish hmid
    (birthPart (baseMap 0 k (m + 2)) p Q B St) (birthPart_sup hcov)
    (fun d _ z hz ↦ app_mem_birthPart (k := k) (n := m + 1) (a := cubeIndex (k + m + 2))
      (cellIndex_eq_cubeIndex (k + m + 2)) H hform z (hstar d z) hz) r ρ hρ hreadStart hA hrZ

end TangleGeneral.Higher

end
