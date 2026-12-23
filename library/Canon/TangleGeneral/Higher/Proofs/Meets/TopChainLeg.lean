import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndValues
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndValuesStage
import Canon.TangleGeneral.Higher.Proofs.Meets.TopChain
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLeg
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTail
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTailKeep

/-!
# The end of the chain at the top axis

Graphs over walls come in from straight frames of fields at the end, with the marks at the end,
read the rows of these fields.  So moving their values to the carried signed marks and releasing
them keep the part at the births and its new middle.  So from a reached choice of graphs with a
move of marks the chain ends at the starts, and the slots of the middle are models of their
readings.

## Main results

* `TangleGeneral.Higher.IsTopMove.wallsIn_readings`: the readings over walls come in.
* `TangleGeneral.Higher.IsTopMove.lineValues_released_mem`: **the values keep the part.**
* `TangleGeneral.Higher.IsTopMove.isWeakEquivalence_topMeetSlot_reading`: **the slots from the
  chain.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Matrix Set
open HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open HigherCat (cellIndex)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {B : Sub (markedTangles π (Mark k (n + 1)))} {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
  {S : SimplexData ((birthPart π (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
    newPart hstep.mem_of_simplicial d :
      ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex) : SSet)}
  {ax : Fin (k + (n + 1))} {G : GraphChoice S ax} {T : TopMove S k n}

/-- **Over walls come in the marks at the source points read the rows at the end**, without weights,
and the tangent planes there are those of the graphs before. -/
theorem IsTopMove.wallsIn_readings (h : IsTopMove G g T) (hone : ∃ i, g i = 1)
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
    (C : FrameChoice S ax R)
    (hsource : ∀ {L} (D : S.Data L),
      C.source D = changeValues (h.values hone (fun _ ↦ 1) D) (G.source (fun _ ↦ 1) D))
    (hpoint : ∀ {L} (D : S.Data L) s, C.point D s = G.point D s)
    (M : IntervalMove C.toGraphChoice.heldEnd) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    (M.toGraphChoice.sourceMark D s).2.2 = 0 ∧
      (∀ x z, horizontal k (n + 1) x = (T.endFields D).framing s.1 *ᵥ z →
        ∀ a, (M.toGraphChoice.sourceMark D s).1 a ⬝ᵥ x = z a) ∧
      (sourceLabel (M.toGraphChoice.source (fun _ ↦ 1) D) (M.toGraphChoice.point D)
          (M.toGraphChoice.point_mem (fun _ ↦ 1) D) s).1.2 =
        (sourceLabel (G.source (fun _ ↦ 1) D) (G.point D) (G.point_mem (fun _ ↦ 1) D) s).1.2 := by
  have key : ∀ {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 2)
      (pathStart (markProj π (Mark k (n + 1)))) (fun i ↦ (d.unop i).len) L.unop.len}
      (_ : C.source D = ρ) (q : TangleGeneral.Labels.points ρ.M) (_ : q.1 = (C.point D s, s)),
      sourceLabel (C.source D) (C.point D) (C.point_mem D) s = ρ.label q := by
    rintro ρ rfl q hq
    exact (C.source D).label_congr (q := ⟨_, C.point_mem D s⟩) hq.symm
  have e := key (hsource D) ⟨(G.point D s, s), G.point_mem _ D s⟩ (by rw [hpoint D s])
  have hmk : M.toGraphChoice.sourceMark D s =
      topEndMark (T.velocity D s) ((T.endFields D).rows s.1) (G.sourceMark D s) :=
    (congrArg (fun z ↦ z.1.1.2) e).trans (h.values_one hone D s _)
  have hF := (h.isTopEndFields D).isTopFields hone (T.side D)
  refine ⟨by rw [hmk]; exact h.weights D s, fun x z hx a ↦ ?_,
    (congrArg (fun z ↦ z.1.2) e :)⟩
  rw [hmk]
  show horizontalIncl k (n + 1) _ ⬝ᵥ x = z a
  rw [horizontalIncl_dotProduct, hx]
  show ((T.endFields D).rows s.1 *ᵥ ((T.endFields D).framing s.1 *ᵥ z)) a = z a
  rw [mulVec_mulVec, hF.rows_framing, one_mulVec]

include hstep in
/-- **Moving the values to the carried signed marks and releasing them keep the part** over walls
come in from straight frames of fields at the end with the marks at the end. -/
theorem IsTopMove.lineValues_released_mem (h : IsTopMove G g T) (hone : ∃ i, g i = 1)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
    (hax : ax = Fin.last (k + n))
    (C : FrameChoice S ax fun D ↦ (T.endFields D).readSlopes fun a ↦ topSlopeMatrix (g a))
    (hframe : ∀ {L} (D : S.Data L), C.frame D = (T.endFields D).frame fun a ↦ topSlopeMatrix (g a))
    (hsource : ∀ {L} (D : S.Data L),
      C.source D = changeValues (h.values hone (fun _ ↦ 1) D) (G.source (fun _ ↦ 1) D))
    (hpoint : ∀ {L} (D : S.Data L) s, C.point D s = G.point D s)
    (haction : C.action = markTwistAction k (n + 1)) (M : IntervalMove C.toGraphChoice.heldEnd)
    (Q : InnerProduct (k + (n + 2)))
    (u : ((birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d :
        ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex) : SSet) ⟶
      withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}))
    (hframing : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      (T.endFields D).framing s.1 = signedEndFraming hone (u.app L (S.toSimplex D)) s)
    (hsrc : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, (T.fields D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (T.slope D s) *ᵥ x) = v) :
    let f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
        C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)) :=
      GraphChoice.lineValues u (carriedMarks hone (fst _ _)
        (signedMarks Q (meetInclusion (Fin.last (n + 1)) g)))
    ∃ hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      M.toGraphChoice.valuedGraph f w D ∈
        (birthPart π (Fin.last (n + 1))
          (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d :
          ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex).obj L,
      let Γ := M.toGraphChoice.valuedChoice f (GraphChoice.lineValues_congr u _)
        (GraphChoice.lineValues_natural u _) hmem
      ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      planeGraphLabelled (Γ.isPlaneField _ D) (Γ.contDiff_centre _ D) (Γ.contDiff_height _ D)
        (Γ.placed _ D) Γ.action (Γ.releasedShare w D) (Γ.source (fun _ ↦ 1) D)
        (sectionPoints _ (Γ.point D) (Γ.point_mem (fun _ ↦ 1) D))
        (fun q ↦ Γ.isSource (fun _ ↦ 1) D q.1.2) ∈
        (birthPart π (Fin.last (n + 1))
          (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d :
          ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex).obj L := by
  intro f
  obtain ⟨a₀, ha₀⟩ := id hone
  have hkeep := fun {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
      (s : ExtSimplex L.unop.len) ↦
    M.toGraphChoice.lineValues_signedMarks_rows hone Q u w D s
      (h.wallsIn_readings hstep hone C hsource hpoint M D s).1 fun x y hx ↦
        (h.wallsIn_readings hstep hone C hsource hpoint M D s).2.1 x y (hx.trans (by rw [hframing]))
  have hsrc' : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k (n + 1))) (sourceLabel (M.toGraphChoice.source (fun _ ↦ 1) D)
        (M.toGraphChoice.point D) (M.toGraphChoice.point_mem (fun _ ↦ 1) D) s)).1 v = 0 ↔
      ∃ x, (T.fields D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (T.slope D s) *ᵥ x) = v := fun D s v ↦ by
    refine Iff.trans (Iff.of_eq (congrArg (· = 0) ?_)) (hsrc D s v)
    exact congrArg (fun p ↦ (p 0).1 v) (h.wallsIn_readings hstep hone C hsource hpoint M D s).2.2
  have hax' : (ax : ℕ) + 1 = k + (n + 1) := by simp [hax]; omega
  have hF := fun {L} (D : S.Data L) ↦ (h.isTopEndFields D).isTopFields hone (T.side D)
  refine ⟨fun w D ↦ M.toGraphChoice.valuedGraph_mem_birthPart_inf_newPart_of_rows hstep _ w D
      haction rfl hπ hBP hall hB (M.toGraphChoice.mem _ D) (hF D) ha₀ hax'
      (fun s ↦ congrArg (fun F ↦ F.centre s.1) (hframe D))
      (fun s ↦ congrArg (fun F ↦ F.plane s.1) (hframe D))
      (fun y s _ ↦ congrArg (fun F ↦ F.timedHeight ax (fun _ ↦ 1) (y, s.1)) (hframe D))
      (hsrc' D) (fun s ↦ (hkeep w D s).1)
      fun s x y hx a ↦ (hkeep w D s).2 x y (hx.trans (by rw [hframing])) a,
    fun w D ↦ GraphChoice.releasedShare_mem_top_of_rows hstep ha₀ hπ hBP hall hB _ w D haction
      (hF D) hax' (fun s ↦ congrArg (fun F ↦ F.centre s.1) (hframe D))
      (fun s ↦ congrArg (fun F ↦ F.plane s.1) (hframe D))
      (fun y s _ ↦ congrArg (fun F ↦ F.timedHeight ax (fun _ ↦ 1) (y, s.1)) (hframe D))
      (slope := T.slope D) (hsrc' D) (fun s ↦ (hkeep (fun _ ↦ 1) D s).1)
      fun s x y hx a ↦ (hkeep (fun _ ↦ 1) D s).2 x y (hx.trans (by rw [hframing])) a⟩

section Chain

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {S : SimplexData (topMeetNewBirths g s d : SSet)}
  {ax : Fin (k + (m + 1))} {G : GraphChoice S ax} {T : TopMove S k m}

/-- Choices over the planes and paths of one which ends in a meet end there, at its parameters. -/
private theorem endFrames_eq_of_same {ax : Fin (k + (m + 1))} {G Γ : GraphChoice S ax}
    (hmeet : G.EndsInMeet (Fin.last (m + 1)) fun i : s ↦ g i)
    (hfix : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
      Γ.plane (fun _ ↦ 1) D x.1 y = y ↔ G.plane (fun _ ↦ 1) D x.1 y = y)
    (hpath : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      (sourceLabel (Γ.source (fun _ ↦ 1) D) (Γ.point D) (Γ.point_mem (fun _ ↦ 1) D) x).1.2 =
        (sourceLabel (G.source (fun _ ↦ 1) D) (G.point D) (G.point_mem (fun _ ↦ 1) D) x).1.2) :
    ∃ hmeet' : Γ.EndsInMeet (Fin.last (m + 1)) fun i : s ↦ g i,
      Γ.endFrames hmeet' = G.endFrames hmeet := by
  have hrange : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      LinearMap.range (Γ.plane (fun _ ↦ 1) D x.1).toLinearMap =
        LinearMap.range (G.plane (fun _ ↦ 1) D x.1).toLinearMap := fun D x ↦ by
    refine Submodule.ext fun y ↦ ⟨?_, ?_⟩ <;> rintro ⟨a, rfl⟩
    · exact ⟨_, (hfix D x _).1 ((Γ.isPlaneField _ D).idem x a)⟩
    · exact ⟨_, (hfix D x _).2 ((G.isPlaneField _ D).idem x a)⟩
  have hmeet' : Γ.EndsInMeet (Fin.last (m + 1)) fun i : s ↦ g i := fun D x ↦ by
    obtain ⟨E, hE, he⟩ := hmeet D x
    exact ⟨E, hE, he.trans (hrange D x).symm⟩
  exact ⟨hmeet', Γ.endFrames_congr hmeet' G hmeet fun D x ↦
    GraphChoice.sourceTurn_congr (hpath D x) (hrange D x)⟩

/-- The planes and heights at the time one of fields at the end are those of the starts of the
parameters. -/
private theorem plane_height_of_fields (hone : ∃ i : s, g i = 1) {L : SimplexCategoryᵒᵖ}
    {F : TopFields k (m + 1) m L.unop.len} (hF : IsTopFields (fun i : s ↦ topSlopeMatrix (g i)) F)
    {z z₀ : (meetFrameSet (Fin.last (m + 1)) (fun i : s ↦ g i) : SSet.{0}).obj L} (hz : z = z₀)
    (x : ExtSimplex L.unop.len) (b : Bool) (hcentre : F.centre x.1 = 0)
    (hframing : F.framing x.1 = topEndFraming b (startDir (smoothPoint z₀ x).1)
      (meetFraming (p := Fin.last (m + 1)) hone (startDir (smoothPoint z₀ x).1))
      (meetMapFactor (Fin.last (m + 1)) hone (startDir (smoothPoint z₀ x).1)))
    (hmodel : ∀ Y, F.model (Y, x.1) = pairAxisProfile true (fun _ ↦ 0)
      (Y / axisEntry (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z₀ x).1)), x.1))
    (hsymm : let E := startDir (smoothPoint z₀ x).1
      let P := meetEndProduct E (meetFraming (p := Fin.last (m + 1)) hone E)
        (meetMapFactor (Fin.last (m + 1)) hone E)
      ∀ y y', F.plane x.1 y ⬝ᵥ P *ᵥ y' = y ⬝ᵥ P *ᵥ F.plane x.1 y')
    {P : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)} (hP : P = F.plane x.1)
    {h : (Fin (k + (m + 1)) → ℝ) → ℝ}
    (hh : ∀ y, h y = StraightFrame.timedHeight (k := k) (n := m + 1) (Fin.last (k + m))
      (F.frame fun i : s ↦ topSlopeMatrix (g i)) (fun _ ↦ 1) (y, x.1)) :
    (let E := startDir (smoothPoint z x).1
      let Q := meetEndProduct E (meetFraming (p := Fin.last (m + 1)) hone E)
        (meetMapFactor (Fin.last (m + 1)) hone E)
      ∀ y y', P y ⬝ᵥ Q *ᵥ y' = y ⬝ᵥ Q *ᵥ P y') ∧
    ∀ y, P y = y → h y = meetStartHeight hone z ((fun i ↦ squeezeScale (Fin.last (m + 1))
      (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z x).1)) i * y i), x.1) := by
  subst hz hP
  exact ⟨hsymm, fun y hy ↦ (hh y).trans
    (hF.timedHeight_frame_one_eq_meetStartHeight b hcentre hframing hmodel hy)⟩

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The slots of the middle at the top axis are models of their readings**, from a reached choice
of graphs with a move of marks to fields at the end over parameters of the meet with a sign and
walls in to the intervals of the starts. -/
theorem IsTopMove.isWeakEquivalence_topMeetSlot_reading (h : IsTopMove G (fun i : s ↦ g i) T)
    (hone : ∃ i : s, g i = 1) (Q : InnerProduct (k + (m + 2))) (hax : ax = Fin.last (k + m))
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m) (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))) S) G.stage)
    (hmove : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      G.valuedGraph (h.values hone) w D ∈ (topMeetNewBirths g s d).obj L)
    (haction : G.action = markTwistAction k (m + 1))
    (hshare : ∀ {L} (D : S.Data L), G.share (fun _ ↦ 1) D = 0)
    (hcentre : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      G.centre (fun _ ↦ 1) D x.1 = (T.fields D).centre x.1)
    (hplane : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D x.1 y = y ↔ (T.fields D).plane x.1 y = y)
    (hheight : ∀ {L} (D : S.Data L) y (x : ExtSimplex L.unop.len) z,
      y - (T.fields D).centre x.1 = (T.endFields D).framing x.1 *ᵥ z →
        G.height (fun _ ↦ 1) D (y, x.1) = (T.fields D).profile (y ax, x.1) + 1 / 2 *
          (((T.endFields D).framing x.1 *ᵥ z) ⬝ᵥ
            (T.fields D).hessian x.1 *ᵥ ((T.endFields D).framing x.1 *ᵥ z)))
    (C : FrameChoice S ax
      fun D ↦ (T.endFields D).readSlopes fun i : s ↦ topSlopeMatrix (g i))
    (hframe : ∀ {L} (D : S.Data L),
      C.frame D = (T.endFields D).frame fun i : s ↦ topSlopeMatrix (g i))
    (hI : ∀ {L} (D : S.Data L), C.intervals D = G.intervals (fun _ ↦ 1) D)
    (hsource : ∀ {L} (D : S.Data L),
      C.source D = changeValues (h.values hone (fun _ ↦ 1) D) (G.source (fun _ ↦ 1) D))
    (hpoint : ∀ {L} (D : S.Data L) x, C.point D x = G.point D x) (hCaction : C.action = G.action)
    (hsrc : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) v,
      (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D x, x), G.point_mem _ D x⟩)).1 v = 0 ↔
      ∃ y, (T.fields D).plane x.1 y = y ∧
        euclidVectorL (k + (m + 2)) (slopeLift ax (T.slope D x) *ᵥ y) = v)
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
      (∀ Y, (T.fields D).model (Y, x.1) = pairAxisProfile true (fun _ ↦ 0)
        (Y / axisEntry (meetMap (Fin.last (m + 1)) hone E), x.1)) ∧
      ∀ y y', (T.fields D).plane x.1 y ⬝ᵥ P *ᵥ y' = y ⬝ᵥ P *ᵥ (T.fields D).plane x.1 y')
    (M : IntervalMove C.toGraphChoice.heldEnd)
    (hfrom : ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = C.intervals D)
    (hto : ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 1) D =
      meetEndIntervals hone (u.app L (S.toSimplex D)).1
        (((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).middleSlot
          (topMeetBirths g s d)).app L (S.toSimplex D) :
            OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1)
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
  have hB := formedSub_le_slopeMeet (p := Fin.last (m + 1)) (s := s) (g := g)
    (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass
  obtain ⟨i₀, -⟩ := id hone
  obtain ⟨hval, hrelease⟩ := h.lineValues_released_mem hs hone (fun _ ↦ toSubmodule_baseGrass)
    (fun _ hz ↦ hz) (markedSub_mono fun h ↦ slopeCondition_le_filtrationCondition
      (slopeCondition_of_slopeMeet h i₀.2)) hB hax C hframe hsource hpoint
    (hCaction.trans haction) M Q u (fun D x ↦ (hend D x).2.1) hsrc
  let f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
      C(ExtSimplex L.unop.len × Mark k (m + 1), Mark k (m + 1)) :=
    GraphChoice.lineValues u (carriedMarks hone (fst _ _)
      (signedMarks Q (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)))
  let Γ₀ := M.toGraphChoice.valuedChoice f (GraphChoice.lineValues_congr u _)
    (GraphChoice.lineValues_natural u _) hval
  let Γ := Γ₀.releaseChoice hrelease
  have hplaneC : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      Γ.plane (fun _ ↦ 1) D x.1 = (T.fields D).plane x.1 := fun D x ↦
    congrArg (fun F ↦ F.plane x.1) (hframe D)
  obtain ⟨hmeet', hz⟩ := endFrames_eq_of_same (Γ := Γ) hmeet
    (fun D x y ↦ by rw [hplaneC]; exact (hplane D x y).symm)
    fun D x ↦ (h.wallsIn_readings hs hone C hsource hpoint M D x).2.2
  have hz' : ∀ {L} (D : S.Data L),
      Γ.tailFrames hmeet' D = (u.app L (S.toSimplex D)).1 := fun D ↦ by
    rw [GraphChoice.tailFrames, hz, ← hu]
    rfl
  subst hax
  have hclauses := fun {L : SimplexCategoryᵒᵖ} (D : S.Data L) (x : ExtSimplex L.unop.len) ↦
    plane_height_of_fields hone ((h.isTopEndFields D).isTopFields hone (T.side D)) (hz' D) x
      _ (hend D x).1 (hend D x).2.1 (hend D x).2.2.1 (hend D x).2.2.2 (hplaneC D x)
      (h := fun y ↦ StraightFrame.timedHeight (k := k) (n := m + 1) (Fin.last (k + m)) (C.frame D)
        (fun _ ↦ 1) (y, x.1))
      fun y ↦ by rw [hframe D]
  have hmarks : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len)
      (z : (meetFrameSet (Fin.last (m + 1)) (fun i : s ↦ g i) : SSet.{0}).obj L),
      z = (u.app L (S.toSimplex D)).1 →
      let A := meetValue hone z x.1
      (sourceLabel (Γ.source (fun _ ↦ 1) D) (Γ.point D) (Γ.point_mem (fun _ ↦ 1) D) x).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (A.comp (axisShift A))))
          (shearRowMark (Fin.last (m + 1)) A ((show C(ExtSimplex L.unop.len, Mark k (m + 1))
            from (signedMarks Q (meetInclusion (Fin.last (m + 1)) fun i : s ↦ g i)).app L
              (u.app L (S.toSimplex D))) x)) := by
    intro L D x z hzu
    subst hzu
    exact (GraphChoice.lineValues_one u _ D x _).trans (carriedMarks_apply hone _ _ _ x)
  exact isWeakEquivalence_topMeetSlot_reading_of_released hone Q d S Γ₀
    ((hreach.topChain hone h hmove C (fun D ↦ (h.isTopEndFields D).isTopFields hone (T.side D))
      hframe hI hsource hpoint hCaction hshare hcentre hplane hheight M hfrom f
      (GraphChoice.lineValues_congr u _) (GraphChoice.lineValues_natural u _) hval
      fun _ D x ↦ GraphChoice.lineValues_zero u _ D x _))
    hrelease hmeet' u (hu.trans hz.symm)
    (fun D ↦ ⟨fun x ↦ (congrArg (fun F ↦ F.centre x.1) (hframe D)).trans (hend D x).1,
      fun x ↦ (hclauses D x).1,
      (hto D).trans (congrArg (fun z ↦ meetEndIntervals hone z _) (hz' D).symm),
      fun x ↦ (hclauses D x).2, fun x ↦ hmarks D x _ (hz' D)⟩) t

end Chain

end TangleGeneral.Higher

end
