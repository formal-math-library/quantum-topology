import Canon.TangleGeneral.Higher.Proofs.Meets.MiddleLeg
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadEquivalence
import Canon.TangleGeneral.Higher.Proofs.Meets.TailEnd

/-!
# The middle leg of a meet from the end of its graphs

Where graphs reached from the squeeze end, after their turns have waited, before the starts of the
moved long boxes at the slots of their families, the scaling by the factors of the squeeze and the
turns back lead to these starts.  So the middle of a meet reads the turns at every slot by a weak
equivalence as soon as such graphs are given.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading_of_startEnd`: **the middle leg.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex cubeLong_le)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot pairIntervals)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ i : s, g i = 1)
  {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
  (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)

include hp hv hv₂ hv₃ hlast in
/-- **The middle leg of a meet** from graphs reached from the squeeze which end, after waiting,
before the starts of the moved long boxes at the slots of their families. -/
theorem isWeakEquivalence_meetSlot_reading_of_startEnd
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {r : Fin (k + (m + 1))} (C : GraphChoice S r) (hmem : C.RelabelMem)
    (hmeet : C.EndsInMeet p fun i : s ↦ g i)
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) S)
      (C.waitStage hmem))
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      C.IsStartEnd hone v hmeet D
        ((((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
            (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
              (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
              IsStarMember d)).app L (S.toSimplex D) :
              OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1)
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) :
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
      meetMiddleReading hone d) :=
  have hscaled := fun {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) ↦
    (C.tailFactors hone hmeet).scaled_mem_inf_newPart
      (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _) (Nat.le_add_left 1 m)
      (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
      (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))
      (fun _ h ↦ h) (markedSub_mono fun h ↦ hone.elim fun i _ ↦
        slopeCondition_le_filtrationCondition (slopeCondition_of_slopeMeet h i.2))
      (C.waitStage hmem) w D
  have hchange := fun {L : SimplexCategoryᵒᵖ} (D : S.Data L) γ hγ ↦
    IsBirthSubpart.changePaths_mem
      (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
      (isBirthSubpart_inf_newPart (isCentredStep_birthMiddle (p := p)
        (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) fun _ h ↦ h)
      (S.toSimplex (((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem)
        hscaled).deform (fun _ ↦ 1) D)) γ hγ
  isWeakEquivalence_meetSlot_reading_of_end hp hone hv hv₂ hv₃ hlast
    (fun hmem ↦ isWeakEquivalence_scaledReadIn_meet hone hv₃ hmem) d S
    (C.isReached_meetTailStage hmem hmeet (fun {L} D ↦ hend L D) hscaled hchange hreach)
    (C.endFrames hmeet)
    (fun L D ↦ by
      convert C.meetTailStage_eq_boxStart hmem hmeet (fun {L} D ↦ hend L D) hscaled hchange D
        using 1) t

end TangleGeneral.Higher

end
