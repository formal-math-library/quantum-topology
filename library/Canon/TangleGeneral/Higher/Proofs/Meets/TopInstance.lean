import Canon.TangleGeneral.Higher.Proofs.Meets.Instance
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignedReading

/-!
# The middle at the births of a meet of the top axis

At the top axis the middle part at the births of a meet with the identity is read by turns from
the frames of the meet with the signs of the covectors.  The step of births in a meet takes this
reading.

## Main definitions

* `TangleGeneral.Higher.topMiddleReading`: **the middle part at the births read with signs.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle CobordismGeneral
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1)

/-- **The middle part at the births of a meet of the top axis read by turns** from frames of the
meet, **with signs**. -/
def topMiddleReading (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) :
    ((birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := (Fin.last (m + 1))) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop
        ({γ : CapTurn k (m + 1) //
          startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (m + 1)) fun i : s ↦ g i} × Bool) :=
  SSet.Subcomplex.homOfLE inf_le_right ≫
    meetSignedReading (g := fun i : s ↦ g i)
      (G := (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).inter
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) rfl)
      (W := birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))))
      hone id (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
      (fun _ _ z hz ↦ (markedSub_inter_iff z).2
        ⟨hz.1, middleOneSub_le slopeMeet_of_filtrationCondition z hz⟩)
      (isCentredStep_birthMiddle (p := (Fin.last (m + 1))) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))) d

end TangleGeneral.Higher

end
