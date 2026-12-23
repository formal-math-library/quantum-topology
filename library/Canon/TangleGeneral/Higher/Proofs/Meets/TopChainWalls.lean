import Canon.TangleGeneral.Higher.Proofs.Meets.TopChainLeg
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndReadings
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetInData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightWalls

/-!
# The chain at the top axis over the chosen walls

Over the walls out chosen for fields at the end of standard cubics, zoomed, moving the marks to
those at the end, the straight move and the walls in to the intervals of the starts stay in the
part at the births and its new middle.  So the slots of the middle are models of their readings
where a reached choice of graphs over these walls has a move of marks to such fields.

## Main results

* `TangleGeneral.Higher.IsTopMove.isWeakEquivalence_topMeetSlot_reading_of_topWalls`: **the slots
  over the chosen walls.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Matrix Set
open HigherBord HigherTangle CobordismGeneral
open CobordismLow.Sites (IsStraightFold pairProfile)
open TangleGeneral.Continuous
open HigherCat (cellIndex)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot)
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {S : SimplexData (topMeetNewBirths g s d : SSet)}
  {G : GraphChoice S (Fin.last (k + m) : Fin (k + (m + 1)))} {T : TopMove S k m}

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The slots of the middle at the top axis are models of their readings**, from a reached choice
of graphs over the chosen walls with a move of marks to standard cubics at the end over parameters
of the meet with a sign. -/
theorem IsTopMove.isWeakEquivalence_topMeetSlot_reading_of_topWalls
    (h : IsTopMove G (fun i : s ↦ g i) T) (hone : ∃ i : s, g i = 1)
    (Q : InnerProduct (k + (m + 2)))
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m) (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))) S) G.stage)
    (haction : G.action = markTwistAction k (m + 1))
    (hshare : ∀ {L} (D : S.Data L), G.share (fun _ ↦ 1) D = 0)
    (hcentre : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      G.centre (fun _ ↦ 1) D x.1 = (T.fields D).centre x.1)
    (hplane : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D x.1 y = y ↔ (T.fields D).plane x.1 y = y)
    (hheight : ∀ {L} (D : S.Data L) y (x : ExtSimplex L.unop.len) z,
      y - (T.fields D).centre x.1 = (T.endFields D).framing x.1 *ᵥ z →
        G.height (fun _ ↦ 1) D (y, x.1) =
          (T.fields D).profile (y (Fin.last (k + m) : Fin (k + (m + 1))), x.1) + 1 / 2 *
          (((T.endFields D).framing x.1 *ᵥ z) ⬝ᵥ
            (T.fields D).hessian x.1 *ᵥ ((T.endFields D).framing x.1 *ᵥ z)))
    (hsrc : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) v,
      (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D x, x), G.point_mem _ D x⟩)).1 v = 0 ↔
      ∃ y, (T.fields D).plane x.1 y = y ∧ euclidVectorL (k + (m + 2))
        (slopeLift (Fin.last (k + m) : Fin (k + (m + 1))) (T.slope D x) *ᵥ y) = v)
    (hread : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y y',
      (T.fields D).plane x.1 y = y → (T.fields D).plane x.1 y' = y' →
      weightedDot (G.sourceMark D x).2.1
        (slopeLift (Fin.last (k + m) : Fin (k + (m + 1))) (T.slope D x) *ᵥ y)
        (slopeLift (Fin.last (k + m) : Fin (k + (m + 1))) (T.slope D x) *ᵥ y') =
        y ⬝ᵥ (T.fields D).product x.1 *ᵥ y')
    (hdual : ∀ {L} (D : S.Data L) x, ∃ r : ℝ, T.velocity D x
        ((covectorValues (G.sourceMark D x) (T.velocity D x))⁻¹ *ᵥ
          Pi.single (Fin.last (m + 1)) 1) =
      r • T.velocity D x (Pi.single (Fin.last (m + 1)) 1))
    {i₀ : s} (hi₀ : g i₀ = 1)
    (hfix : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      ∀ x : ExtSimplex L.unop.len,
        (IsTopMove.endFrame (fun i : s ↦ g i) T D).fixed x.1 =
          (IsTopMove.endFrame (fun i : s ↦ g i) T D').fixed x.1 ∧
        (T.endFields D).readSlopes (fun i : s ↦ topSlopeMatrix (g i)) x.1 i₀ =
          (T.endFields D').readSlopes (fun i : s ↦ topSlopeMatrix (g i)) x.1 i₀)
    (hfixnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (x : ExtSimplex L'.unop.len),
      (IsTopMove.endFrame (fun i : s ↦ g i) T (S.comap φ D)).fixed x.1 =
          (IsTopMove.endFrame (fun i : s ↦ g i) T D).fixed
            (ExtSimplex.map φ.unop.toOrderHom x).1 ∧
        (T.endFields (S.comap φ D)).readSlopes (fun i : s ↦ topSlopeMatrix (g i)) x.1 i₀ =
          (T.endFields D).readSlopes (fun i : s ↦ topSlopeMatrix (g i))
            (ExtSimplex.map φ.unop.toOrderHom x).1 i₀)
    (hmeet : G.EndsInMeet (Fin.last (m + 1)) fun i : s ↦ g i)
    (u : (topMeetNewBirths g s d : SSet.{0}) ⟶
      withSign (meetFrameSet (Fin.last (m + 1)) (fun i : s ↦ g i) : SSet.{0}))
    (hu : u ≫ fst _ _ = G.endFrames hmeet)
    (hend : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      let z := (u.app L (S.toSimplex D)).1
      let E := startDir (smoothPoint z x).1
      let P := meetEndProduct E (meetFraming (p := Fin.last (m + 1)) hone E)
        (meetMapFactor (Fin.last (m + 1)) hone E)
      (T.fields D).centre x.1 = 0 ∧
      (T.endFields D).framing x.1 = signedEndFraming hone (u.app L (S.toSimplex D)) x ∧
      (∀ Y, (T.fields D).model (Y, x.1) =
        pairProfile 0 (Y / axisEntry (meetMap (Fin.last (m + 1)) hone E))) ∧
      ∀ y y', (T.fields D).plane x.1 y ⬝ᵥ P *ᵥ y' = y ⬝ᵥ P *ᵥ (T.fields D).plane x.1 y')
    (W : InTargets (n := m + 1) S d)
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → s →
      Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}
    (T₀ : StraightStarts S d i₀ R)
    (e₀ f₀ : NaturalFunction (topMeetNewBirths g s d : SSet.{0}))
    (hR₀ : ∀ (a : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) → ∀ y, (topSlopeMatrix (g i₀) *ᵥ y) a = y r)
    (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1))
    (hwalls : ∀ {L} (D : S.Data L), G.intervals (fun _ ↦ 1) D = W.topWalls T₀
      (fun D ↦ (h.isTopEndFields D).isTopFields hone (T.side D)) hR₀ hax hfix hfixnat e₀ f₀ D)
    (htarget : ∀ {L} (D : S.Data L), W.target D = meetEndIntervals hone (u.app L (S.toSimplex D)).1
      (((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).middleSlot (topMeetBirths g s d)).app L (S.toSimplex D) :
        OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1)
    (a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ)
    (hprofile : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) Y,
      (T.fields D).profile (Y, x.1) = pairProfile 0 (Y / a D x))
    (hscale : ∀ {L} (D : S.Data L) x, 0 < a D x ∧ 4 * a D x ≤ W.width.value (S.toSimplex D) x ∧
      4 * axisEntry (meetMap (Fin.last (m + 1)) hone
        (startDir (smoothPoint (u.app L (S.toSimplex D)).1 x).1)) ≤
          W.width.value (S.toSimplex D) x)
    (hg : ∀ {L} (D : S.Data L) x,
      (W.foldReach T₀).value (S.toSimplex D) x ≤ e₀.value (S.toSimplex D) x)
    (hstart : ∀ {L} (D : S.Data L),
      (∃ t₁ t₂, IsStraightFold (lastTwoIntervals (T₀.intervals D))
        (fun z ↦ (T₀.frame D).profile (z.1, z.2.1)) t₁ t₂) ∧
      (∀ x : ExtSimplex L.unop.len,
        let μ := fun y ↦ (T₀.frame D).profile (y, x.1)
        let o := (T₀.frame D).centre x.1 (Fin.last (k + m) : Fin (k + (m + 1)))
        (IsInflectedProfile μ o ∧ deriv μ o ≤ 0) ∧
        o ∈ Ioo ((T₀.intervals D (axisDir k (m + 1))).a 0 x)
          ((T₀.intervals D (axisDir k (m + 1))).b (Fin.last _) x)) ∧
      (T₀.frame D).model = modelProfile (T₀.frame D).profile ∧
      Avoids
        (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T₀.frame D)
          (Fin.last (k + (m + 1))))
        (T₀.intervals D (Fin.last (k + (m + 1)))) ∧
      Continuous
        (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T₀.frame D)
          (Fin.last (k + (m + 1)))) ∧
      IsSurrounded (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T₀.frame D))
        (T₀.intervals D))
    (hzoom : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len), (T₀.frame D).endSlope x.1 < 0 ∧
      W.shift D x.1 (Fin.last (k + (m + 1))) = (T₀.frame D).endValue x.1 ∧
      W.size D x.1 (Fin.last (k + (m + 1))) = inflectionRadius ((T₀.frame D).endSlope x.1) ^ 3)
    (hside : ∀ {L} (D : S.Data L) r,
      sideOf (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T₀.frame D) r)
          (T₀.intervals D r) =
        sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals
          (((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).middleSlot (topMeetBirths g s d)).app L (S.toSimplex D) :
            OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1 r))
    (t : OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show topMeetNewBirths g s d ≤
          newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).mem_of_simplicial d
          from inf_le_right) ≫
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
      topMiddleReading hone d) := by
  let hs := isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
    (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) (baseMap 0 k (m + 2))))
  have hπ : ∀ x, (baseMap 0 k (m + 2) x).toSubmodule = basePlane 0 k (m + 2) :=
    fun _ ↦ toSubmodule_baseGrass
  have hB := formedSub_le_slopeMeet (p := Fin.last (m + 1)) (s := s) (g := g)
    (π := baseMap 0 k (m + 2)) hπ
  have hall : markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
      (baseMap 0 k (m + 2)) ≤ markedSub
        (filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 2))
          (baseMap 0 k (m + 2)) :=
    markedSub_mono fun h ↦ slopeCondition_le_filtrationCondition
      (slopeCondition_of_slopeMeet h i₀.2)
  have hF := fun {L} (D : S.Data L) ↦ (h.isTopEndFields D).isTopFields hone (T.side D)
  have hw : ∀ {L} (D : S.Data L), IsEndWalled (fun i : s ↦ g i) T D
      (Fin.last (k + m) : Fin (k + (m + 1))) (G.intervals (fun _ ↦ 1) D) := fun D ↦ by
    rw [hwalls D]
    exact W.isEndWalled_topWalls T₀ hF hR₀ hax hfix hfixnat e₀ f₀ D (a D) _
      (fun x ↦ ⟨(hscale D x).1, (exists_isRowPositive_meetMap hone
          (smoothPoint (u.app _ (S.toSimplex D)).1 x).2).choose_spec.axisEntry_pos,
        (hscale D x).2.1, (hscale D x).2.2⟩)
      (hprofile D) (fun x ↦ (hend D x).2.2.1) (hg D) (hstart D) (hzoom D)
  have hmodel : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      ∃ Y, deriv (fun y ↦ (T.fields D).model (y, x.1)) Y < 0 := fun D x ↦ by
    have e := (isInflectedProfile_mul_pairProfile one_pos (exists_isRowPositive_meetMap hone
      (smoothPoint (u.app _ (S.toSimplex D)).1 x).2).choose_spec.axisEntry_pos).2
    simp only [one_mul] at e
    exact ⟨0, lt_of_eq_of_lt (congrArg (deriv · 0) (funext fun Y ↦ (hend D x).2.2.1 Y)) e⟩
  have hmove : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      G.valuedGraph (h.values hone) w D ∈ (topMeetNewBirths g s d).obj L := fun w D ↦
    h.valuedGraph_mem hone hs w D haction (hshare D) hπ (fun _ h ↦ h) hall hB (G.mem _ D) rfl
      (hcentre D) (hplane D) (hheight D)
      (isPlanePlaced_straight_of_walled (hw D) fun _ ↦ 0) (hsrc D) (hdual D)
  let C := h.straightChoice hone hplane (fun w D ↦ isPlanePlaced_straight_of_walled (hw D) w)
    (fun w D ↦ h.straightGraph_mem_of_walled hone hs D haction (hshare D) hπ (fun _ h ↦ h) hall hB
      (hmove _ D) rfl (hcentre D) (hplane D) (hheight D) (hsrc D) (hread D) (hmodel D) (hw D) w)
    (fun e x ↦ (hfix e x).1) fun φ D x ↦ (hfixnat φ D x).1
  obtain ⟨M, hfrom, hto⟩ := C.exists_meetWallsIn_starts hone hs
    (fun {L} D ↦ ((hs.middleSlot (topMeetBirths g s d)).app L (S.toSimplex D) :
      OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1)
    hF hax (Nat.succ_pos m) (fun _ ↦ rfl) (fun D ↦ (hF D).readSlopes_lift hR₀)
    (fun D ↦ (hF D).continuous_readSlopes) (fun e x ↦ (hfix e x).2)
    (fun φ D x ↦ (hfixnat φ D x).2) (fun _ h ↦ h) hall hπ
    (fun {L} D ↦ (u.app L (S.toSimplex D)).1) W T₀ e₀ f₀ hi₀
    (fun D x ↦ ⟨(hend D x).1, ⟨_, (hend D x).2.1⟩, (hend D x).2.2.1, (hscale D x).2.2⟩)
    htarget hg hwalls hstart hzoom hside hB rfl fun {L} D x ↦ by
      have hr := (h.isTopEndFields D).topEndMark_readings hone (T.side D) x
        (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) rfl (a := T.slope D x) (h.weights D x)
        (hread D x)
      have hv : ((C.source D).label ⟨(C.point D x, x), C.point_mem D x⟩).1.1.2 =
          topEndMark (T.velocity D x) ((T.endFields D).rows x.1) (G.sourceMark D x) :=
        h.values_one hone D x _
      refine ⟨T.slope D x, hsrc D x, fun y y' hy hy' ↦ ?_, fun b y _ ↦ ?_, ?_⟩
      · rw [hv]
        exact hr.1 y y' hy hy'
      · rw [hv]
        exact hr.2.1 b y
      · rw [hv]
        exact hr.2.2
  exact h.isWeakEquivalence_topMeetSlot_reading hone Q rfl hreach hmove haction hshare hcentre
    hplane hheight C (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) haction.symm hsrc
    hmeet u hu
    (fun D x ↦ ⟨(hend D x).1, (hend D x).2.1,
      fun Y ↦ ((hend D x).2.2.1 Y).trans (by
        simp [pairAxisProfile, TangleGeneral.Generation.chirality]),
      (hend D x).2.2.2⟩)
    M hfrom hto t

end TangleGeneral.Higher

end
