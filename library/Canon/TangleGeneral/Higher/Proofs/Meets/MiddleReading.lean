import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPlane
import Canon.TangleGeneral.Higher.Proofs.Meets.MiddleChain
import Canon.TangleGeneral.Higher.Proofs.Meets.MiddleTail
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows
import Canon.TangleGeneral.Higher.Proofs.Meets.StartEndData

/-!
# The middle of a meet from a move of framings to the chosen maps

A move of framings reached from the squeeze which ends at the models of the chosen maps of the
frames of a meet leads, by walls in, the flat weight, release and waiting, to graphs which end
before the starts at the slots of the families.  So where such a move is given, with the graphs of
these deformations in the part, the middle of the meet reads the turns at every slot by a weak
equivalence.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading_of_dualChoice`: **the middle from a
  move of framings.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open HigherCat (cellIndex)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (OffBoundary newPart partSlot)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

/-- **The middle of a meet from a move of framings.**  The move is reached from the squeeze and
ends at the models of the chosen maps of the parameters at its end, with the carried marks there;
the graphs on the way in, of the factor, of the release and of the waiting stay in the part. -/
theorem isWeakEquivalence_meetSlot_reading_of_dualChoice (hp : (p : ℕ) ≤ m)
    (hone : ∃ i : s, g i = 1) {a₀ : s} (ha₀ : g a₀ = 1)
    {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    (C : DualChoice S (Fin.last (k + m)) (fun i : s ↦ slopeMatrix p (g i)) a₀)
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) S)
      C.dualStage)
    (slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))))
    (hslot : ∀ {L} (D : S.Data L), slot D =
      ((((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
          (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
            (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
            IsStarMember d)).app L (S.toSimplex D) :
            OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d)).1)
    (u : ∀ {L}, S.Data L → (meetFrameSet p fun i : s ↦ g i : SSet.{0}).obj L)
    (hframes : ∀ {L} (D : S.Data L),
      C.toGraphChoice.tailFrames (DualChoice.endsInMeet hp hone C) D = u D)
    (he : ∀ {L} (D : S.Data L) x, IsMeetEndAt hone (C.ends D) (u D) x)
    (hvalue : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      (sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D) x).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
          ((meetValue hone (u D) x.1).comp (axisShift (meetValue hone (u D) x.1)))))
          (shearRowMark p (meetValue hone (u D) x.1) v))
    (side : ∀ {L}, S.Data L → ∀ r, Fin ((d.unop r).len + 1) → Bool)
    (hin : ∀ {L} (D : S.Data L), IsWalledIn p
      ((C.isDualEnds D).saddlePath rfl m.succ_pos
        fun a r _ hr y ↦ by rw [ha₀]; exact slopeMatrix_one_mulVec hp a hr y)
      1 (side D) (C.intervals D) (meetEndIntervals hone (u D) (slot D)))
    (hinMem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      dualGraph (C.isDualEnds D) C.action
        (C.isPlanePlaced_meetIn hone rfl m.succ_pos
          (fun a r _ hr y ↦ by rw [ha₀]; exact slopeMatrix_one_mulVec hp a hr y) slot side hin w D)
        (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈
      (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
          IsStarMember d ⊓
        newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).mem_of_simplicial d).obj L)
    (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      let E := (C.ends D).withEndFactor
        ((C.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) w)
      IsPlanePlaced (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) a₀ fun _ ↦ 1).centre
        (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) a₀ fun _ ↦ 1).plane
        ((E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) a₀ fun _ ↦ 1).timedHeight
          (Fin.last (k + m)) fun _ ↦ 0)
        (meetEndIntervals hone (u D) (slot D)))
    (hlowered : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      dualGraph ((C.isDualEnds D).withMovedFactor (f := fun _ ↦ 6 * ((m : ℝ) + 2)) contDiff_const
        (fun _ ↦ by positivity) w) C.action (hplaced w D)
        (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈
      (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
          IsStarMember d ⊓
        newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).mem_of_simplicial d).obj L)
    (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      meetEndIntervals hone (u D) (slot D) = meetEndIntervals hone (u D') (slot D'))
    (natural₁ : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L),
      meetEndIntervals hone (u (S.comap φ D)) (slot (S.comap φ D)) =
        fun a ↦ (meetEndIntervals hone (u D) (slot D) a).spatial φ.unop.toOrderHom)
    (hrel : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      let Φ := C.loweredEnd hone u slot congr₁ natural₁ hplaced hlowered
      planeGraphLabelled (Φ.isPlaneField _ D) (Φ.contDiff_centre _ D) (Φ.contDiff_height _ D)
        (Φ.placed _ D) Φ.action (Φ.releasedShare w D) (Φ.source (fun _ ↦ 1) D)
        (sectionPoints _ (Φ.point D) (Φ.point_mem (fun _ ↦ 1) D))
        (fun q ↦ Φ.isSource (fun _ ↦ 1) D q.1.2) ∈
      (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
          IsStarMember d ⊓
        newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).mem_of_simplicial d).obj L)
    (hrelabel : ((C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered
        hrel).symmetrised hone
        (C.endsInMeet_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel
          (DualChoice.endsInMeet hp hone C))
        fun _ _ _ ↦ rfl).RelabelMem)
    (t : OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d) :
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
  have hmeet : C.toGraphChoice.EndsInMeet p fun i : s ↦ g i := DualChoice.endsInMeet hp hone C
  have hslot₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → slot D = slot D' :=
    fun e ↦ by rw [hslot, hslot, e]
  have hslot₂ : ∀ {L L'} (f : L ⟶ L') (D : S.Data L), slot (S.comap f D) = slot D := fun f D ↦ by
    rw [hslot, hslot, S.toSimplex_comap, NatTrans.naturality_apply]
    rfl
  have hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D' := fun e ↦ by
    rw [← hframes, ← hframes, C.toGraphChoice.tailFrames_congr _ e]
  have hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      u (S.comap f D) = (meetFrameSet p fun i : s ↦ g i : SSet.{0}).map f (u D) := fun f D ↦ by
    rw [← hframes, ← hframes, C.toGraphChoice.tailFrames_comap]
  exact isWeakEquivalence_meetSlot_reading_of_startEnd hp hone hv hv₂ hv₃ hlast d S _ hrelabel _
    (SimplexData.Stage.IsReached.meetChain hone C hreach slot hslot₁ hslot₂ rfl
      m.succ_pos _ hu hun side hin hinMem (fun _ _ ↦ 6 * ((m : ℝ) + 2))
      (fun _ ↦ contDiff_const) (fun _ _ ↦ by positivity) (fun e ↦ ⟨congr₁ e, fun _ ↦ rfl⟩)
      (fun φ D ↦ ⟨natural₁ φ D, fun _ ↦ rfl⟩) hplaced hlowered hrel _ hrelabel)
    (fun L D ↦ hslot D ▸ C.isStartEnd_symmetrised hone v u slot congr₁ natural₁ hplaced hlowered
      hrel hmeet hp (by rw [ha₀]) D (hframes D) (he D) (hvalue D)) t

end TangleGeneral.Higher

end
