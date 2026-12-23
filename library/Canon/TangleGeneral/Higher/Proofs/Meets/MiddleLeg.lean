import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPairs

/-!
# The middle leg of the births in a meet

On the new middle of the part at the births in a meet, a deformation reached from the squeeze which
ends on a slot at the starts of the moved long boxes reads the turns there by a weak equivalence,
as soon as the scaled turns of the moved configurations are those of the meet up to homotopy.  So
such deformations give the last input of the pairs of a meet at the slots of its middle.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading_of_isReached`: **the middle leg.**
* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading_of_end`: the same from parameters of
  all the families.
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

/-- **The middle leg at a slot of a meet** from a deformation reached from the squeeze which ends
there at the starts of the moved long boxes of some parameters of the families. -/
theorem isWeakEquivalence_meetSlot_reading_of_isReached
    (hρ : ∀ hmem, Canon.IsWeakEquivalence ((meetPairFamily p hone).scaledReadIn
      (meetMarks hone v)
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) hmem))
    {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {last : S.Stage}
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) S) last)
    (u : (partSlot ((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
          (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
            (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
            IsStarMember d)) t : SSet.{0}) ⟶ meetParameters p g s)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L)
      (ht : (((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
            (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
              (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
              IsStarMember d)).app L (S.toSimplex D) :
        OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) = t),
        (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 =
          (((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).startModel
            (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
              (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
              IsStarMember d)
            (boxStart (meetBend hone v))
            (fun {_} z ↦ boxStart_mem_birthMiddle _
              (cellPathEnd_meetBend hp hone hv hlast fun z ↦
                meetConfiguration_mem_formed hp hone hv hv₂ hv₃ hlast z) z)
            (not_mem_unmarked_boxStart (not_mem_meetBend_start hone v))
            (fun {_} z ↦ boxStart_mem_birthPart
              (meetBend_mem_birthFormed hp hone hv hv₂ hv₃ hlast)
              (fun d {_} z hz ↦ meetBend_mem_star hone v d z hz) z) t).app L
            (u.app L ⟨S.toSimplex D, ht⟩)).1.1) :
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
      meetMiddleReading hone d) := by
  obtain ⟨c, Ψ, rfl, hjoin₀, hjoin⟩ := hreach
  have hT := cellPathEnd_meetBend hp hone hv hlast fun z ↦
    meetConfiguration_mem_formed hp hone hv hv₂ hv₃ hlast z
  have hU : ∀ (L : SimplexCategoryᵒᵖ) (z : (meetParameters p g s).obj L),
      (birthMiddle p (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).Mem
          (((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ meetBend hone v).app
            (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), z)) := fun L z ↦ by
    rw [hT]
    exact (((Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m)))
      (tensorRight (meetParameters p g s)) ≫ meetCells hp hone hv hlast fun z ↦
        meetConfiguration_mem_formed hp hone hv hv₂ hv₃ hlast z).app _).app L _).2
  have hmem := fun {L : SimplexCategoryᵒᵖ} (z : (meetParameters p g s).obj L)
      (x : ExtSimplex L.unop.len) ↦
    scaledTurns_mem_meetFrames hone (meetPairFamily p hone) (meetMarks hone v)
      pairIntervals_spatial (isPlacedOver_meetPairFamily hone)
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) hT hU
      (not_mem_meetBend_start hone v) z x
  exact isWeakEquivalence_boxSlot_reading_of_squeezed _ (isOpenCondition_isPairClass _ _)
    (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
    (fun _ h ↦ h) hT
    (not_mem_meetBend_start hone v) (meetBend_mem_birthFormed hp hone hv hv₂ hv₃ hlast)
    (fun d {_} z hz ↦ meetBend_mem_star hone v d z hz) _ _ (hρ hmem)
    (meetMiddleReading_eq_scaledReadIn hone (meetPairFamily p hone) (meetMarks hone v)
      pairIntervals_spatial (isPlacedOver_meetPairFamily hone)
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) hT hmem d)
    t S Ψ hjoin₀ hjoin u hend

include hp hv hv₂ hv₃ hlast in
/-- **The middle leg of a meet** from a deformation reached from the squeeze which ends at the
starts of the moved long boxes of parameters read from the families, each at its own slot. -/
theorem isWeakEquivalence_meetSlot_reading_of_end
    (hρ : ∀ hmem, Canon.IsWeakEquivalence ((meetPairFamily p hone).scaledReadIn
      (meetMarks hone v)
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) hmem))
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {last : S.Stage}
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) S) last)
    (u : ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶
      meetParameters p g s)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 =
        ((boxStart (meetBend hone v)).app d).app L
          (ULift.up ((((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
            (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
              (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
              IsStarMember d)).app L (S.toSimplex D) :
              OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1,
            u.app L (S.toSimplex D)))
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
  isWeakEquivalence_meetSlot_reading_of_isReached hp hone hv hv₂ hv₃ hlast hρ t S hreach
    ((partSlot _ t).ι ≫ u) fun L D ht ↦ by
      subst ht
      exact hend L D

end TangleGeneral.Higher

end
