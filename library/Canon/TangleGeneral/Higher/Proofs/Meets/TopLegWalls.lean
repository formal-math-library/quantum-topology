import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegFront
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegWallsOut

/-!
# Walls out of the chosen frames at the top axis

With the data of the leg the frames at the top are natural straight starts.  So their intervals
may be the walls of natural numbers above the bound of their ends, and walls out join the
contraction along the axis to the zoomed straight graphs of the chosen frames.

## Main definitions

* `TangleGeneral.Higher.topChoiceStarts`: the starts with the data of the leg.

## Main results

* `TangleGeneral.Higher.isPlanePlaced_topChoiceWalls`: **the chosen frames are placed.**
* `TangleGeneral.Higher.isReached_topLegFront_walls`: **the zoomed graphs are reached** through
  walls out.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 2))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hp : (p : ℕ) = m + 1) {a₀ : ι} (hg : g a₀ = 1)
  {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))

/-- **The starts of the chosen frames**: those of the data of the leg. -/
abbrev topChoiceStarts :=
  topLegStarts h hπ hB hBP hall T hp hg hax
    (fun z ↦ isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z)
    (fun f z s ↦ birthLegData_map h (Nat.le_add_left 1 m) hπ hB hBP hall
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z f s)

/-- **Their frames are straight starts.** -/
theorem isStraightStart_topChoice {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    IsStraightStart p ax (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T
        (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
          (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))).app L z))
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z)
      (birthLegCentre h (Nat.le_add_left 1 m) hπ hB hBP hall z)
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z) :=
  isStraightStart_topLeg h hπ hB hBP hall T hp hg hax
    (fun z ↦ isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z)
    (fun z s ↦ birthLegProfile_eq_foldValue h (Nat.le_add_left 1 m) hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z s) z

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).endReach
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z) s ≤ u.value z s)

include hu in
/-- **Over their walls the chosen frames are placed** at all times. -/
theorem isPlanePlaced_topChoiceWalls {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let F := (topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w)
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m)
        (p := p) hp (fun _ ↦ 1) z) :=
  (topChoiceStarts h hπ hB hBP hall T hp hg hax).isPlanePlaced_wallsAt u v hax
    (Nat.le_add_left 1 m) hp
    (fun z ↦ isStraightStart_topChoice h hπ hB hBP hall T hp hg hax z) hu w z

/-- The walls of the chosen frames are natural. -/
theorem topChoiceWalls_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m) (p := p) hp
        (fun _ ↦ 1) ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ ((topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m)
        (p := p) hp (fun _ ↦ 1) z a).spatial f.unop.toOrderHom :=
  (topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt_map u v hax (Nat.le_add_left 1 m) hp
    (fun z ↦ isStraightStart_topChoice h hπ hB hBP hall T hp hg hax z) f (fun _ ↦ 1) z

/-- **Through walls out the squeeze reaches the zoomed graphs of the chosen frames**, when the
graphs of the straight move and of the zooms stay in the part, as those of walls out do. -/
theorem isReached_topLegFront_walls
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      let hdata := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
        (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z
      frameGraph hdata.isStraightFrame
        (isPlanePlaced_topChoiceWalls h hπ hB hBP hall T hp hg hax u v hu w z)
        (markTwistAction k (m + 1))
        (markedFamily (squeezeAgainMap T (birthLegAcrossStage h
          (Nat.le_add_left 1 m) hπ hB hBP hall T
            (topLegFlat h hπ hB hBP hall hp hg hax)
            (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
          (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall
            (topLegFlat h hπ hB hBP hall hp hg hax)
            (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)) z)
        (inflectionSource (Nat.le_add_left 1 m) hdata.hasMemberCharts hdata.exists_inflection)
        (inflectionSource_mem (Nat.le_add_left 1 m) hdata.hasMemberCharts hdata.exists_inflection)
        (hdata.isSource hax) ∈
        (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d).obj L) :
    let C := topLegChoice h hπ hB hBP hall T hp hg hax
      (fun z ↦ (topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m)
        (p := p) hp (fun _ ↦ 1) z)
      (topChoiceWalls_map h hπ hB hBP hall T hp hg hax u v)
      (isPlanePlaced_topChoiceWalls h hπ hB hBP hall T hp hg hax u v hu) hmem
    ∀ (N : NormalNumbers T) (K : CoordinateFactors k (m + 1) T)
      (base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ)
      (hbase : ∀ {L} (E : T.Data L), ContDiff ℝ ∞ (base E))
      (hpoint : ∀ {L} (E : T.Data L) (s : ExtSimplex L.unop.len),
        C.toGraphChoice.point E s = euclidVectorL (k + (m + 2)) (base E s.1))
      (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : T.Data L),
        (N.weightedZoom K C.toGraphChoice base hbase hpoint).labelled w E ∈
          (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
            newPart h.mem_of_simplicial d).obj L),
      SimplexData.Stage.IsReached
        (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB (Nat.le_add_left 1 m)
          (isGoodOffHorizontal_classCondition _ _) hBP h T)
        ((N.weightedZoom K C.toGraphChoice base hbase hpoint).toGraphChoice hzoom).stage := by
  intro C N K base hbase hpoint hzoom
  let S := topChoiceStarts h hπ hB hBP hall T hp hg hax
  have hS := fun {L : SimplexCategoryᵒᵖ}
      (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_topChoice h hπ hB hBP hall T hp hg hax z
  have hmove : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : T.Data L)
      (hJ : IsPlanePlaced (C.frame E).centre (C.frame E).plane
        ((C.frame E).timedHeight ax fun _ ↦ 0)
        (S.wallsAt u v hax (Nat.le_add_left 1 m) (p := p) hp w (T.toSimplex E))),
      frameGraph (C.isStraightFrame E) hJ C.action (C.source E) (C.point E) (C.point_mem E)
          (C.isSource E) ∈
        (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d).obj L := fun w E hJ ↦
    frameGraph_topLegWallsAt_mem h hπ hB hBP hall T hp hg hax u v w (T.toSimplex E) hJ
  exact isReached_topLegFront h hπ hB hBP hall T hp hg hax _ _ _ hmem
    (C.startWalls S u v hax (Nat.le_add_left 1 m) (p := p) hp hS (fun _ ↦ rfl) hmove)
    (fun E ↦ C.startWalls_zero S u v hax (Nat.le_add_left 1 m) hp hS (fun _ ↦ rfl) hmove E)
    (fun E ↦ C.startWalls_one S u v hax (Nat.le_add_left 1 m) hp hS (fun _ ↦ rfl) hmove
      (fun _ ↦ rfl) E)
    N K base hbase hpoint hzoom

end TangleGeneral.Higher

end
