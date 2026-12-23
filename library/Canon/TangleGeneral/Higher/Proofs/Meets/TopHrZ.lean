import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontSides
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontSlots
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontSources
import Canon.TangleGeneral.Higher.Proofs.Meets.TopPairsBinding

/-!
# The slots of the middle at the top axis

The parameters of the meet with a sign and the fields at the end are taken at the chosen frames over
the bound of the ends, so the numbers of the walls may exceed what the targets over these ask.  The
zoomed front over these walls then has the same planes and sources, hence the same parameters, and
makes the slots of the middle at the top axis models of their readings.  So the meets have aligned
pairs at the top axis.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_topMeetSlot_reading`: **the slots are models of their
  readings.**
* `TangleGeneral.Higher.hasAlignedPairs_signedOldCells_top`: **aligned pairs at the top axis.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Matrix Set
open HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (cubeRegion cubeOld)
open TangleGeneral.Continuous
open HigherCat (cellIndex)
open TangleGeneral.Labels (pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot chirality)
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The slots of the middle are constant along maps of vertices. -/
theorem IsCentredStep.middleSlot_map {N : ℕ} {F : Local.Diagram N} {M : PointMarking F}
    {U : Local.Sub F} (h : IsCentredStep M U) {K : (Fin N → SimplexCategory)ᵒᵖ}
    (Z : (F.obj K).Subcomplex) {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (D : ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}).obj L) :
    (h.middleSlot Z).app L' (((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) :
      SSet.{0}).map φ D) = (h.middleSlot Z).app L D :=
  NatTrans.naturality_apply (h.middleSlot Z) φ D

section Same

variable {k m : ℕ} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {r : Fin (k + (m + 1))} {G G' : GraphChoice S r}

/-- **Graphs with the same sources, points and planes at the end end in the same meets with the
same frames and marks.** -/
theorem GraphChoice.endFrames_eq_of_same
    (hs : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), G.source w D = G'.source w D)
    (hp : ∀ {L} (D : S.Data L), G.point D = G'.point D)
    (hP : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), G.plane w D = G'.plane w D)
    {ι : Type} {p : Fin (m + 2)} {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
    (hmeet : G.EndsInMeet p g) :
    ∃ hmeet' : G'.EndsInMeet p g, G.endFrames hmeet = G'.endFrames hmeet' ∧
      ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len), G.sourceMark D x = G'.sourceMark D x := by
  refine ⟨fun D x ↦ ?_, G.endFrames_congr hmeet G' _ fun D x ↦ GraphChoice.sourceTurn_congr ?_ ?_,
    fun D x ↦ ?_⟩
  · obtain ⟨E, hE, e⟩ := hmeet D x
    exact ⟨E, hE, e.trans (congrArg (fun P ↦ LinearMap.range (P x.1).toLinearMap)
      (hP (fun _ ↦ 1) D))⟩
  · exact congrArg (fun z ↦ z.1.2) (sourceLabel_congr _ _ (hs _ D) (congrArg (fun f ↦ f x) (hp D)))
  · rw [hP]
  · exact congrArg (fun z ↦ z.1.1.2) (sourceLabel_congr (ho := G.point_mem (fun _ ↦ 1) D)
      (ho' := G'.point_mem (fun _ ↦ 1) D) _ _ (hs _ D) (congrArg (fun f ↦ f x) (hp D)))

end Same

section Parameters

variable {k m : ℕ} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {ι : Type} [Fintype ι] {ax : Fin (k + (m + 1))}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (C C' : FrameChoice S ax R) (K : CoordinateFactors k (m + 1) S)
  (hne : ∀ {L} (D : S.Data L) u,
    (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last (m + 1))) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0)
  {base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 1 + 1)) → ℝ}
  {hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D)}
  {hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C.point D s = euclidVectorL (k + (m + 1 + 1)) (base D s.1)}
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    ((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint).labelled w D ∈
      Z.obj L)
  (hone : ∃ i, g i = 1) (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
  (hmark : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), ∃ ε,
    (C.frame D).IsEndMark ax s.1 (R D) g (a D s) ε (C.toGraphChoice.sourceMark D s))
  (hK : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    K.factor D s.1 = halfWeightFactor (C.toGraphChoice.sourceMark D s).2.2)
  (hacongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ s, a D s = a D' s)
  (hanat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    a (S.comap φ D) s = a D (ExtSimplex.map φ.unop.toOrderHom s))

include hmark hK hacongr hanat in
/-- **Parameters of the meet with a sign over the planes of a zoomed front.** -/
theorem FrameChoice.exists_topFrontParameters :
    ∃ (hmeet : (((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
        ).toGraphChoice hzoom).EndsInMeet (Fin.last (m + 1)) g)
      (u : (Z : SSet.{0}) ⟶ withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})),
      u ≫ fst _ _ = (((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
        ).toGraphChoice hzoom).endFrames hmeet ∧
      (∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) y,
        zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C.frame D).plane s.1 y = y ↔
          ∃ z, startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 z = y) ∧
      ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      0 < chirality (show Bool from (u.app L (S.toSimplex D)).2) *
        (Matrix.of fun b i ↦ ((((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase
            hpoint).toGraphChoice hzoom).sourceMark D s).1 b ⬝ᵥ
          (slopeLift (k := k) (n := m + 1) ax ((C.topMeetMove K hne hneg hone u a).slope D s) *ᵥ
            startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 (Pi.single i 1))).det := by
  exact ⟨_, _, C.topFrontParameters_fst K hne hneg hzoom hone a hmark hK hacongr hanat,
    -- Bare variables for their eta expansions, which the kernel compares slowly.
    fun D s y ↦ C.zoomedPlane_topFrontParameters_iff K (@hne) (@hneg) (@hzoom) D hone (@a)
      (@hmark) (@hK) (@hacongr) (@hanat) s y,
    fun D s ↦ C.sign_topFrontParameters_pos K (@hne) (@hneg) (@hzoom) D hone (@a) (@hmark) (@hK)
      (@hacongr) (@hanat) s⟩

/-- **Choices with the same frames, sources and points have these parameters too.** -/
theorem FrameChoice.parameters_of_frame
    (hne' : ∀ {L} (D : S.Data L) u,
      (C'.frame D).lift u (dualRow ((C'.frame D).rows u) (Fin.last (m + 1))) ax ≠ 0)
    (hneg' : ∀ {L} (D : S.Data L) u, (C'.frame D).endSlope u < 0)
    {hpoint' : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C'.point D s = euclidVectorL (k + (m + 1 + 1)) (base D s.1)}
    (hzoom' : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      ((C'.endNumbers hne' hneg').weightedZoom K C'.toGraphChoice base hbase hpoint').labelled w D ∈
        Z.obj L)
    (e : ∀ {L} (D : S.Data L), C.frame D = C'.frame D)
    (es : ∀ {L} (D : S.Data L), C.source D = C'.source D)
    (ep : ∀ {L} (D : S.Data L), C.point D = C'.point D)
    (u : (Z : SSet.{0}) ⟶ withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}))
    (hmeet : (((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom).EndsInMeet (Fin.last (m + 1)) g)
    (hu : u ≫ fst _ _ = (((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom).endFrames hmeet)
    (hsign : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      0 < chirality (show Bool from (u.app L (S.toSimplex D)).2) *
        (Matrix.of fun b i ↦ ((((C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase
            hpoint).toGraphChoice hzoom).sourceMark D s).1 b ⬝ᵥ
          (slopeLift (k := k) (n := m + 1) ax ((C.topMeetMove K hne hneg hone u a).slope D s) *ᵥ
            startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 (Pi.single i 1))).det) :
    ∃ hmeet' : (((C'.endNumbers hne' hneg').weightedZoom K C'.toGraphChoice base hbase hpoint'
        ).toGraphChoice hzoom').EndsInMeet (Fin.last (m + 1)) g,
      u ≫ fst _ _ = (((C'.endNumbers hne' hneg').weightedZoom K C'.toGraphChoice base hbase hpoint'
        ).toGraphChoice hzoom').endFrames hmeet' ∧
      ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      0 < chirality (show Bool from (u.app L (S.toSimplex D)).2) *
        (Matrix.of fun b i ↦ ((((C'.endNumbers hne' hneg').weightedZoom K C'.toGraphChoice base
            hbase hpoint').toGraphChoice hzoom').sourceMark D s).1 b ⬝ᵥ
          (slopeLift (k := k) (n := m + 1) ax ((C'.topMeetMove K hne' hneg' hone u a).slope D s) *ᵥ
            startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 (Pi.single i 1))).det := by
  obtain ⟨hmeet', he, hm⟩ := GraphChoice.endFrames_eq_of_same
    (G' := ((C'.endNumbers hne' hneg').weightedZoom K C'.toGraphChoice base hbase hpoint'
      ).toGraphChoice hzoom')
    (fun w D ↦ (C.weightedZoom_eq_of_frame C' K base hbase hpoint hpoint' e es w D).1)
    (fun D ↦ ep D)
    (fun w D ↦ (C.weightedZoom_eq_of_frame C' K base hbase hpoint hpoint' e es w D).2) hmeet
  refine ⟨hmeet', hu.trans he, fun D s ↦ ?_⟩
  rw [← hm D s, ← C.topMeetMove_eq_of_frame C' K hne hneg hne' hneg' hone u a e]
  exact hsign D s

end Parameters

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The slots of the middle at the top axis are models of their readings.** -/
theorem isWeakEquivalence_topMeetSlot_reading (Q : InnerProduct (k + (m + 2)))
    (hone : ∃ i : s, g i = 1) (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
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
  obtain ⟨i₀, hi₀⟩ := id hone
  have hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1) := by
    simp only [Fin.val_last]
    omega
  let hs := isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))
  have hπ : ∀ x, (baseMap 0 k (m + 2) x).toSubmodule = basePlane 0 k (m + 2) :=
    fun _ ↦ toSubmodule_baseGrass
  have hB := formedSub_le_slopeMeet (p := Fin.last (m + 1)) (s := s) (g := g)
    (π := baseMap 0 k (m + 2)) hπ
  have hall := markedSub_mono (π := baseMap 0 k (m + 2))
    fun {U e w} (h : (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s
      ).Good U e w) ↦ slopeCondition_le_filtrationCondition (slopeCondition_of_slopeMeet h i₀.2)
  let S := SimplexData.self (topMeetNewBirths g s d : SSet.{0})
  let T₀ := topChoiceStarts hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
  let hu₀ : ∀ {L : SimplexCategoryᵒᵖ} (z : (topMeetNewBirths g s d : SSet.{0}).obj L) x,
      (T₀.frame z).endReach (T₀.intervals z) x ≤ T₀.endBound.value z x :=
    endReach_le_endBound_topChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
  let C₀ := topEndBoundChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
  have hne₀ := fun {L} (D : S.Data L) w ↦ endAxis_topWallsChoice_ne_zero hs hπ hB (fun _ h ↦ h)
    hall S rfl hi₀ hax T₀.endBound T₀.endBound hu₀ D w
  have hneg₀ := fun {L} (D : S.Data L) w ↦ (endNumbers_topWallsChoice hs hπ hB (fun _ h ↦ h)
    hall S rfl hi₀ hax T₀.endBound T₀.endBound hu₀ D w).1
  obtain ⟨base, hbase, hpoint⟩ := exists_base_topWallsChoice hs hπ hB (fun _ h ↦ h) hall S rfl
    hi₀ hax T₀.endBound T₀.endBound hu₀
  let K := topChoiceFactors hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
  let a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ) := fun D ↦
    topChoiceSlope hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax D
  have hacongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ x, a D x = a D' x :=
    fun e x ↦ congrArg (fun z ↦ a z x) e
  have hanat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (x : ExtSimplex L'.unop.len),
      a (S.comap φ D) x = a D (ExtSimplex.map φ.unop.toOrderHom x) :=
    fun φ D x ↦ topChoiceSlope_map hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax φ D x
  have hzoom₀ := fun {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) ↦
    weightedZoom_topWallsChoice_mem hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
      T₀.endBound T₀.endBound hu₀ (C₀.endNumbers hne₀ hneg₀) K base hbase hpoint w D
  have hmark₀ := fun {L} (D : S.Data L) (x : ExtSimplex L.unop.len) ↦ isEndMark_topWallsChoice
    hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax T₀.endBound T₀.endBound hu₀ D x
  have hK₀ := fun {L} (D : S.Data L) (x : ExtSimplex L.unop.len) ↦ factor_topChoiceFactors
    hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax T₀.endBound T₀.endBound hu₀ D x
  -- The parameters at the end, over the bound of the ends.
  obtain ⟨hmeet₀, u, hu₁, hrange, hsign⟩ :=
    C₀.exists_topFrontParameters K hne₀ hneg₀ hzoom₀ hone a hmark₀ hK₀ hacongr hanat
  -- The targets and the numbers.
  let fr : ∀ {L}, S.Data L →
      (meetFrameSet (Fin.last (m + 1)) (fun i : s ↦ g i) : SSet.{0}).obj L :=
    fun {L} D ↦ (u.app L D).1
  have hfr' : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L), fr (S.comap φ D) =
      (meetFrameSet (Fin.last (m + 1)) (fun i : s ↦ g i) : SSet.{0}).map φ (fr D) := fun φ D ↦
    congrArg Prod.fst (NatTrans.naturality_apply u φ D)
  let slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))) :=
    fun {L} D ↦ ((hs.middleSlot (topMeetBirths g s d)).app L D :
      OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1
  have hslot' : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L), slot (S.comap φ D) = slot D := fun φ D ↦
    congrArg Subtype.val (hs.middleSlot_map (topMeetBirths g s d) φ D)
  have hR₀ : ∀ (b : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + b →
      (r : ℕ) = k + (m + 1) + b - (m + 1 + 1) → ∀ y, (topSlopeMatrix (g i₀) *ᵥ y) b = y r :=
    fun b r hb hr y ↦ by rw [hi₀]; exact topSlopeMatrix_one_mulVec_timed hb hr y
  let M₀ := C₀.topMeetMove K hne₀ hneg₀ hone u a
  have hF : ∀ {L} (D : S.Data L),
      IsTopFields (fun i : s ↦ topSlopeMatrix (g i)) (M₀.endFields D) :=
    fun D ↦ C₀.isTopFields_topMeetMove K D hne₀ hneg₀ hone u a rfl hmark₀ hK₀ hrange
  have hc := fun {L} {D D' : S.Data L} (e : S.toSimplex D = S.toSimplex D')
    (x : ExtSimplex L.unop.len) ↦ C₀.frame_endFields_topMeetMove_congr K hne₀ hneg₀ hone u a
      (fun i : s ↦ topSlopeMatrix (g i)) i₀ e x
  have hn := fun {L L'} (φ : L ⟶ L') (D : S.Data L) (x : ExtSimplex L'.unop.len) ↦
    C₀.frame_endFields_topMeetMove_natural K hne₀ hneg₀ hone u a
      (fun i : s ↦ topSlopeMatrix (g i)) i₀ φ D x
  let f₀ : NaturalFunction (topMeetNewBirths g s d : SSet.{0}) :=
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
  let W := topFrontTargets hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax K hone fr
    (fun e ↦ congrArg (fun z ↦ fr z) e) hfr' slot (fun e ↦ congrArg (fun z ↦ slot z) e) hslot'
  let U := W.topRadiusBound T₀ f₀
  let V := W.topNumberBound T₀ f₀ (F := fun D ↦ M₀.endFields D) hF hR₀ hax hc hn f₀
  let hU : ∀ {L : SimplexCategoryᵒᵖ} (z : (topMeetNewBirths g s d : SSet.{0}).obj L) x,
      (T₀.frame z).endReach (T₀.intervals z) x ≤ U.value z x := W.endReach_le_topRadiusBound T₀ f₀
  let C₁ := topWallsChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax U V hU
  have hne := fun {L} (D : S.Data L) w ↦ endAxis_topWallsChoice_ne_zero hs hπ hB (fun _ h ↦ h)
    hall S rfl hi₀ hax U V hU D w
  have hend := fun {L} (D : S.Data L) w ↦ endNumbers_topWallsChoice hs hπ hB (fun _ h ↦ h)
    hall S rfl hi₀ hax U V hU D w
  have hneg := fun {L} (D : S.Data L) w ↦ (hend D w).1
  have hzoom := fun {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) ↦
    weightedZoom_topWallsChoice_mem hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax U V hU
      (C₁.endNumbers hne hneg) K base hbase hpoint w D
  have hreach := isReached_topWallsFront hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
    U V hU (C₁.endNumbers hne hneg) K base hbase hpoint
  -- The zoomed front over the numbers has the same ends.
  obtain ⟨hmeet, hu₂, hsign₁⟩ := C₀.parameters_of_frame C₁ K hne₀ hneg₀ hzoom₀ hone a hne hneg
    hzoom (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) u hmeet₀ hu₁ hsign
  have hmove := FrameChoice.topMeetMove_eq_of_frame C₀ C₁ K hne₀ hneg₀ hne hneg hone u a fun _ ↦ rfl
  have hW := fun {L} (D : S.Data L) ↦ topFrontTargets_spec hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax
    K hone fr (fun e ↦ congrArg (fun z ↦ fr z) e) hfr' slot (fun e ↦ congrArg (fun z ↦ slot z) e)
    hslot' D
  have hspec := fun {L} (D : S.Data L) ↦ topChoiceStarts_spec hs hπ hB (fun _ h ↦ h) hall S rfl
    hi₀ hax K hone fr (fun e ↦ congrArg (fun z ↦ fr z) e) hfr' slot
    (fun e ↦ congrArg (fun z ↦ slot z) e) hslot' f₀ D
  exact C₁.isWeakEquivalence_topMeetSlot_reading_of_front hne hneg
    (fun D w ↦ (hend D w).2)
    (fun D x ↦ centre_topChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax D x)
    K base hbase hpoint hzoom hreach hone Q rfl a hacongr hanat
    (fun D x ↦ isEndMark_topWallsChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax U V hU D x)
    (fun D x ↦ factor_topChoiceFactors hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax U V hU D x)
    (fun D x w ↦ source_topWallsChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax U V hU D x w)
    hmeet u hu₂ hrange hsign₁ hi₀ W (T₀.onData S) (W.tailRadius T₀ f₀) f₀ hR₀ hax
    (fun D ↦ (intervals_topFront hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax K hone fr
      (fun e ↦ congrArg (fun z ↦ fr z) e) hfr' slot (fun e ↦ congrArg (fun z ↦ slot z) e) hslot'
      f₀ f₀ hF hR₀ hc hn base hbase hpoint D).trans
        (W.topWalls_congr (T₀.onData S) hF _ hR₀ hax hc _ hn _ _ f₀
          (fun D ↦ congrArg (fun M ↦ M.endFields D) hmove) D))
    (fun D ↦ (hW D).1) (fun D x ↦ ((hW D).2 x).2)
    (fun D x ↦ (hspec D).2.2 x) (fun D ↦ (hspec D).1) (fun D x ↦ (hspec D).2.1 x)
    (fun D r ↦ sideOf_startPoint_topChoice hs hπ hB (fun _ h ↦ h) hall S rfl hi₀ hax D r) t

/-- **The meets with the identity at the top axis have aligned pairs.** -/
theorem hasAlignedPairs_signedOldCells_top (Q : InnerProduct (k + (m + 2)))
    (hle : cubeOld (k + m) ≤ cubeRegion (k + m)) :
    HasAlignedPairs (signedOldCells Q
      (𝟙 (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0})) hle) :=
  hasAlignedPairs_signedOldCells_of_middle Q hle fun _ _ hone _ d t ↦
    isWeakEquivalence_topMeetSlot_reading Q hone d t

end TangleGeneral.Higher

end
