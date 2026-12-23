import Canon.TangleGeneral.Higher.Proofs.Meets.EndRelease
import Canon.TangleGeneral.Higher.Proofs.Meets.LegMembers
import Canon.TangleGeneral.Higher.Proofs.Meets.LegStartEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.MiddleReading

/-!
# The middle of a meet from the base of a move of framings

A base of moves of framings whose marks at the end are those carried by the chosen maps of natural
parameters of a meet, over planes which are lifts along the slopes of its products at the end,
gives the values, the lowering of the factor, the release and the waiting which the middle of the
meet asks.  So where the move of the base is reached from the squeeze and walls in from it stay in
the part, the middle reads the turns at every slot by a weak equivalence.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading_of_dualBase`: **the middle from a
  base.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open HigherCat (cellIndex)
open TangleGeneral.Labels (baseMap pathStart)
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

/-- **The middle of a meet from the base of a move of framings.**  The move is reached from the
squeeze, its parameters at the end are the given ones, it ends at the models of their chosen maps
with the carried marks, and walls in from it to the starts stay in the part. -/
theorem isWeakEquivalence_meetSlot_reading_of_dualBase (hp : (p : ℕ) ≤ m)
    {a₀ : s} (ha₀ : g a₀ = 1)
    {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    (G : DualBase S (Fin.last (k + m)) (fun i : s ↦ slopeMatrix p (g i)) a₀) (placed) (mem)
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) S)
      (G.toDualChoice placed mem).dualStage)
    (φ : ((birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
        IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet) ⟶
      (meetFrameSet p fun i : s ↦ g i : SSet.{0}))
    (hframes : (G.toDualChoice placed mem).toGraphChoice.endFrames
      (DualChoice.endsInMeet hp ⟨a₀, ha₀⟩ (G.toDualChoice placed mem)) = φ)
    (he : ∀ {L} (D : S.Data L) x, IsMeetEndAt (⟨a₀, ha₀⟩ : ∃ i : s, g i = 1) (G.ends D)
      (φ.app L (S.toSimplex D)) x)
    (a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ)
    (hproduct : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      let F := startDir (smoothPoint (φ.app L (S.toSimplex D)) x).1
      (G.ends D).endProduct x.1 = meetValueProduct F
        (meetFraming (p := p) (⟨a₀, ha₀⟩ : ∃ i : s, g i = 1) F)
        (meetMapFactor p (⟨a₀, ha₀⟩ : ∃ i : s, g i = 1) F) (a D x))
    (hsrc : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) q,
      (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))
          ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩)).1 q = 0 ↔
        ∃ y, (G.ends D).plane x.1 y = y ∧
          euclidVectorL (k + (m + 2)) (slopeLift (Fin.last (k + m)) (a D x) *ᵥ y) = q)
    (hwt₀ : ∀ {L} (D : S.Data L) x,
      ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩).1.1.2.2.2 = 0)
    (hwt₁ : ∀ {L} (D : S.Data L) x, (G.endMark D x).2.2 = 0)
    (hmark : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      let A := meetValue (⟨a₀, ha₀⟩ : ∃ i : s, g i = 1) (φ.app L (S.toSimplex D)) x.1
      G.endMark D x = (markTwistAction k (m + 1)).act
        (timesEuclid (horizontalLift (A.comp (axisShift A)))) (shearRowMark p A v))
    (slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))))
    (hslot : ∀ {L} (D : S.Data L), slot D =
      ((((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
          (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
            (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
            IsStarMember d)).app L (S.toSimplex D) :
            OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d)).1)
    (hside : ∀ {L} (D : S.Data L) b,
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot D) b) 0 = false ∧
        sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot D) b)
          (Fin.last _) = true)
    (hdesc : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      ∃ X, deriv (fun X ↦ (G.ends D).startProfile (X, x.1)) X < 0)
    (hfactor : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      1 ≤ (G.ends D).startFactor x.1)
    (side : ∀ {L}, S.Data L → ∀ r, Fin ((d.unop r).len + 1) → Bool)
    (hin : ∀ {L} (D : S.Data L), IsWalledIn p
      ((G.isDualEnds D).saddlePath (ax := Fin.last (k + m)) rfl m.succ_pos
        fun b r _ hr y ↦ by rw [ha₀]; exact slopeMatrix_one_mulVec hp b hr y)
      1 (side D) (G.intervals D)
      (meetEndIntervals (⟨a₀, ha₀⟩ : ∃ i : s, g i = 1) (φ.app L (S.toSimplex D)) (slot D)))
    (hinMem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      dualGraph (G.isDualEnds D) (markTwistAction k (m + 1))
        ((G.toDualChoice placed mem).isPlanePlaced_meetIn (⟨a₀, ha₀⟩ : ∃ i : s, g i = 1) rfl
          m.succ_pos (fun b r _ hr y ↦ by rw [ha₀]; exact slopeMatrix_one_mulVec hp b hr y) slot
          side hin w D)
        (G.source (fun _ ↦ 1) D) (G.point D) (G.point_mem_source _ D) (G.isSource_source _ D) ∈
      (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
          IsStarMember d ⊓
        newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).mem_of_simplicial d).obj L)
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
      meetMiddleReading ⟨a₀, ha₀⟩ d) := by
  have hone : ∃ i : s, g i = 1 := ⟨a₀, ha₀⟩
  have hB := formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) (g := g) (p := p) (s := s)
    fun _ ↦ toSubmodule_baseGrass
  have hall : markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)) ≤
      markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) (baseMap 0 k (m + 2)) :=
    markedSub_mono fun h ↦ slopeCondition_le_filtrationCondition
      (slopeCondition_of_slopeMeet h a₀.2)
  let h := isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
    (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))
  let u : ∀ {L}, S.Data L → (meetFrameSet p fun i : s ↦ g i : SSet.{0}).obj L :=
    fun {L} D ↦ φ.app L (S.toSimplex D)
  have hvalue : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      (sourceLabel (G.source (fun _ ↦ 1) D) (G.point D) (G.point_mem_source _ D) x).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
          ((meetValue hone (u D) x.1).comp (axisShift (meetValue hone (u D) x.1)))))
          (shearRowMark p (meetValue hone (u D) x.1) v) := fun D x ↦
    G.mark_sourceLabel_one hp (by rw [ha₀]) D (u D) hv hv₂ hlast x (he D x).framing (hproduct D x)
      (fun q hq ↦ let ⟨y, _, hy⟩ := (hsrc D x q).1 hq; ⟨y, hy⟩) (hmark D x)
  have congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      meetEndIntervals hone (u D) (slot D) = meetEndIntervals hone (u D') (slot D') :=
    fun e ↦ by simp only [u, hslot, e]
  have natural₁ : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      meetEndIntervals hone (u (S.comap f D)) (slot (S.comap f D)) =
        fun b ↦ (meetEndIntervals hone (u D) (slot D) b).spatial f.unop.toOrderHom :=
    fun f D ↦ by
      simp only [u, hslot, S.toSimplex_comap]
      exact meetEndIntervals_natural hone φ (h.middleSlot _) f (S.toSimplex D)
  refine isWeakEquivalence_meetSlot_reading_of_dualChoice hp hone ha₀ hv hv₂ hv₃ hlast d S
    (G.toDualChoice placed mem) hreach slot hslot u ?_ he hvalue side hin hinMem
    (G.isPlanePlaced_lowered hp ha₀ u he slot)
    (G.dualGraph_mem_lowered hp ha₀ h (fun _ h ↦ h) hB hall u he a hsrc hwt₀ hwt₁ slot hside
      hdesc hfactor)
    congr₁ natural₁
    (fun w D ↦ DualChoice.releasedGraph_mem hp h (fun _ h ↦ h) hB hall _ u slot ha₀ congr₁
      natural₁ _ _ rfl hv hv₂ hv₃ hlast w D (he D) (fun x ↦ ⟨a D x, hproduct D x, hsrc D x⟩)
      (hvalue D))
    (DualChoice.relabelMem_symmetrised_releasedEnd ha₀ h (fun _ h ↦ h) hB _ u slot congr₁
      natural₁ _ _ _ (DualChoice.endsInMeet hp hone _)) t
  intro L D
  exact congrArg (fun ψ ↦ ψ.app L (S.toSimplex D)) hframes

end TangleGeneral.Higher

end
