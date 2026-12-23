import Canon.TangleGeneral.Higher.Proofs.Meets.TopChainWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetReadings
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMoveFrames
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTailNumbers

/-!
# The slots of the middle from a zoomed front at the top axis

Straight frames at the top axis which end at cubics descending at their centres, with marks read as
by them along natural slopes, normalised by the zoom with scaled weights, move their marks to
fields at the end over parameters of the meet with a sign of their zoomed planes.  So where these
zoomed graphs are reached over the walls chosen for such fields, the slots of the middle at the top
axis are models of their readings.

## Main results

* `TangleGeneral.Higher.FrameChoice.isWeakEquivalence_topMeetSlot_reading_of_front`: **the slots
  from a front.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Matrix Set
open HigherBord HigherTangle CobordismGeneral
open CobordismLow.Sites (IsStraightFold pairProfile)
open TangleGeneral.Continuous
open HigherCat (cellIndex)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot chirality)
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {S : SimplexData (topMeetNewBirths g s d : SSet)}
  {R₁ : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → s →
    Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The slots of the middle at the top axis are models of their readings**, from reached zooms
with scaled weights of straight frames over the chosen walls, whose marks are read as by them along
natural slopes, with parameters of the meet with a sign of their planes. -/
theorem FrameChoice.isWeakEquivalence_topMeetSlot_reading_of_front
    (C₁ : FrameChoice S (Fin.last (k + m) : Fin (k + (m + 1))) R₁)
    (hne : ∀ {L} (D : S.Data L) v, (C₁.frame D).lift v
      (dualRow ((C₁.frame D).rows v) (Fin.last (m + 1)))
        (Fin.last (k + m) : Fin (k + (m + 1))) ≠ 0)
    (hneg : ∀ {L} (D : S.Data L) v, (C₁.frame D).endSlope v < 0)
    (hcubic : ∀ {L} (D : S.Data L) v Y, (C₁.frame D).model (Y, v) = inflectionCubic
      ((C₁.frame D).endInflection v) ((C₁.frame D).endValue v) ((C₁.frame D).endSlope v) Y)
    (hcentre : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      (C₁.frame D).centre x.1 (Fin.last (k + m) : Fin (k + (m + 1))) =
        (C₁.frame D).endInflection x.1)
    (K : CoordinateFactors k (m + 1) S)
    (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 1 + 1)) → ℝ)
    (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      C₁.point D x = euclidVectorL (k + (m + 1 + 1)) (base D x.1))
    (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).labelled w D ∈
        (topMeetNewBirths g s d).obj L)
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m) (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))) S)
      (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).toGraphChoice
        hzoom).stage)
    (hone : ∃ i : s, g i = 1) (Q : InnerProduct (k + (m + 2)))
    (haction : C₁.action = markTwistAction k (m + 1))
    (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
    (hacongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ x, a D x = a D' x)
    (hanat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (x : ExtSimplex L'.unop.len),
      a (S.comap φ D) x = a D (ExtSimplex.map φ.unop.toOrderHom x))
    (hmark : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len), ∃ ε,
      (C₁.frame D).IsEndMark (Fin.last (k + m) : Fin (k + (m + 1))) x.1 (R₁ D)
        (fun i : s ↦ g i) (a D x) ε (C₁.toGraphChoice.sourceMark D x))
    (hK : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      K.factor D x.1 = halfWeightFactor (C₁.toGraphChoice.sourceMark D x).2.2)
    (hsource : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) v,
      (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))
        ((C₁.source D).label ⟨(C₁.point D x, x), C₁.point_mem D x⟩)).1 v = 0 ↔
      ∃ y, (C₁.frame D).plane x.1 y = y ∧ euclidVectorL (k + (m + 2))
        (slopeLift (Fin.last (k + m) : Fin (k + (m + 1))) (a D x) *ᵥ y) = v)
    (hmeet : (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom).EndsInMeet (Fin.last (m + 1)) fun i : s ↦ g i)
    (u : (topMeetNewBirths g s d : SSet.{0}) ⟶
      withSign (meetFrameSet (Fin.last (m + 1)) (fun i : s ↦ g i) : SSet.{0}))
    (hu : u ≫ fst _ _ = (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase
      hpoint).toGraphChoice hzoom).endFrames hmeet)
    (hrange : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
      zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C₁.frame D).plane x.1 y = y ↔
        ∃ z, startDir (smoothPoint (u.app L (S.toSimplex D)).1 x).1 z = y)
    (hsign : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      0 < chirality (show Bool from (u.app L (S.toSimplex D)).2) *
        (Matrix.of fun b i ↦ ((((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase
            hpoint).toGraphChoice hzoom).sourceMark D x).1 b ⬝ᵥ
          (slopeLift (k := k) (n := m + 1) (Fin.last (k + m))
              ((C₁.topMeetMove K hne hneg hone u a).slope D x) *ᵥ
            startDir (smoothPoint (u.app L (S.toSimplex D)).1 x).1 (Pi.single i 1))).det)
    {i₀ : s} (hi₀ : g i₀ = 1) (W : InTargets (n := m + 1) S d)
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → s →
      Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}
    (T₀ : StraightStarts S d i₀ R)
    (e₀ f₀ : NaturalFunction (topMeetNewBirths g s d : SSet.{0}))
    (hR₀ : ∀ (a : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) → ∀ y, (topSlopeMatrix (g i₀) *ᵥ y) a = y r)
    (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1))
    (hwalls : ∀ {L} (D : S.Data L),
      (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).toGraphChoice
        hzoom).intervals (fun _ ↦ 1) D = W.topWalls T₀
          (F := fun D ↦ (C₁.topMeetMove K hne hneg hone u a).endFields D)
          (R₀ := fun i : s ↦ topSlopeMatrix (g i))
          (fun D ↦ C₁.isTopFields_topMeetMove K D hne hneg hone u a rfl hmark hK hrange) hR₀ hax
          (fun e x ↦ C₁.frame_endFields_topMeetMove_congr K hne hneg hone u a _ i₀ e x)
          (fun φ D x ↦ C₁.frame_endFields_topMeetMove_natural K hne hneg hone u a _ i₀ φ D x)
          e₀ f₀ D)
    (htarget : ∀ {L} (D : S.Data L), W.target D = meetEndIntervals hone (u.app L (S.toSimplex D)).1
      (((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).middleSlot (topMeetBirths g s d)).app L (S.toSimplex D) :
        OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1)
    (hwidth : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      4 * K.factor D x.1 (Fin.last (k + m) : Fin (k + (m + 1))).castSucc ≤
          W.width.value (S.toSimplex D) x ∧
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
    (hscale : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len), (T₀.frame D).endSlope x.1 < 0 ∧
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
  have hP : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
      meetEndPlane hone (u.app L (S.toSimplex D)).1 x.1 y = y ↔
        ∃ z, startDir (smoothPoint (u.app L (S.toSimplex D)).1 x).1 z = y := fun D x y ↦
    (meetEndPlane_eq_self_iff hone _ x y).trans Iff.rfl
  have hends := fun {L} (D : S.Data L) (x : ExtSimplex L.unop.len) ↦
    C₁.weightedZoom_end_meetEndFields K base hbase hne hneg hpoint rfl hcubic hzoom hone D
      (u.app L (S.toSimplex D)).1 (meetEndPlane hone (u.app L (S.toSimplex D)).1)
      (fun v ↦ (C₁.frame D).zoomedMetric (C₁.normalisedFactor K D) v) (hcentre D) (hP D) (hrange D)
      x
  exact (C₁.isTopMove_topMeetMove K hne hneg hone u a hzoom rfl hmark hK hrange hacongr hanat
    hsign).isWeakEquivalence_topMeetSlot_reading_of_topWalls hone Q hreach haction
    (fun _ ↦ rfl) (fun D x ↦ (hends D x).1) (fun D x y ↦ (hends D x).2.1 y)
    (fun D y x z hy ↦ by
      rw [(hends D x).2.2 y, show y = _ by simpa [topMeetMove, meetEndFields,
        StraightFrame.zoomedFields] using hy]
      rfl)
    (fun D x v ↦ C₁.source_topMeetMove K D hne hneg hone u a hzoom hrange x (hsource D x) v)
    (fun D x y y' hy hy' ↦ C₁.product_topMeetMove K D hne hneg hone u a hzoom hrange x
      (hmark D x).choose_spec (hK D x) hy hy')
    (fun D x ↦ C₁.exists_dual_topMeetMove K D hne hneg hone u a hzoom rfl hmark hK hrange x)
    hi₀ (fun e x ↦ C₁.frame_endFields_topMeetMove_congr K hne hneg hone u a _ i₀ e x)
    (fun φ D x ↦ C₁.frame_endFields_topMeetMove_natural K hne hneg hone u a _ i₀ φ D x)
    hmeet u hu
    (fun D x ↦ ⟨rfl, by
        simp only [topMeetMove, TopFields.withEndFraming, meetEndDir, meetEndDual, meetEndFactor,
          startValue, toSimplex_val]
        rfl,
      model_meetEndFields hone _ _ _ _ _ x, meetEndPlane_symm hone _ x⟩)
    W T₀ e₀ f₀ hR₀ hax hwalls htarget
    (fun D x ↦ K.factor D x.1 (Fin.last (k + m) : Fin (k + (m + 1))).castSucc)
    (fun D x Y ↦ profile_meetEndFields hone _ _ _ _ _ x Y)
    (fun D x ↦ ⟨K.pos D _ _, hwidth D x⟩) hg hstart hscale hside t

end TangleGeneral.Higher

end
