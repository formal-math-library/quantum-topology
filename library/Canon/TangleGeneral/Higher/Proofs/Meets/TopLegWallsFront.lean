import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameZoom
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegMem
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegWalls

/-!
# The front of the middle leg at the top axis over the walls

Over the walls of natural numbers above the bound of their ends the graphs of the straight move of
the chosen frames stay in the new part at the births, as those of walls out do at the start.  The
walls keep the windows squeezed again, so the second derivatives at the time one are allowed and
the weighted normalising zooms stay too.  So the squeeze reaches these zooms with no more
hypotheses.

## Main definitions

* `TangleGeneral.Higher.topWallsChoice`: **the chosen frames over the walls.**

## Main results

* `TangleGeneral.Higher.frameGraph_topChoiceWalls_mem`: their straight move stays.
* `TangleGeneral.Higher.weightedZoom_topWallsChoice_mem`: their zooms stay.
* `TangleGeneral.Higher.exists_base_topWallsChoice`: their points are smooth.
* `TangleGeneral.Higher.isReached_topWallsFront`: **the zooms are reached.**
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

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).endReach
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z) s ≤ u.value z s)

include hu in
/-- **The straight move over the walls stays** in the part at all times. -/
theorem frameGraph_topChoiceWalls_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let hdata := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z
    frameGraph hdata.isStraightFrame
      (isPlanePlaced_topChoiceWalls h hπ hB hBP hall T hp hg hax u v hu w z)
      (markTwistAction k (m + 1))
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
          (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
        (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)) z)
      (inflectionSource (Nat.le_add_left 1 m) hdata.hasMemberCharts hdata.exists_inflection)
      (inflectionSource_mem (Nat.le_add_left 1 m) hdata.hasMemberCharts hdata.exists_inflection)
      (hdata.isSource hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d).obj L :=
  frameGraph_topLegWalls_mem h hπ hB hBP hall T hp hg hax u v hu z
    (frameGraph_topLegWallsAt_mem h hπ hB hBP hall T hp hg hax u v (fun _ ↦ 1) z
      (isPlanePlaced_topChoiceWalls h hπ hB hBP hall T hp hg hax u v hu (fun _ ↦ 0) z)) w

include hu in
/-- **The chosen frames over the walls.** -/
def topWallsChoice : FrameChoice T ax fun E ↦
    topBirthSlopeAt ax (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall (T.toSimplex E)) g :=
  topLegChoice h hπ hB hBP hall T hp hg hax
    (fun z ↦ (topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m)
      (p := p) hp (fun _ ↦ 1) z)
    (topChoiceWalls_map h hπ hB hBP hall T hp hg hax u v)
    (isPlanePlaced_topChoiceWalls h hπ hB hBP hall T hp hg hax u v hu)
    (frameGraph_topChoiceWalls_mem h hπ hB hBP hall T hp hg hax u v hu)

/-- Their points have smooth coordinates at all vectors, as the normalising zooms ask. -/
theorem exists_base_topWallsChoice :
    ∃ base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ,
      (∀ {L} (E : T.Data L), ContDiff ℝ ∞ (base E)) ∧
      ∀ {L} (E : T.Data L) (s : ExtSimplex L.unop.len),
        (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice.point E s =
          euclidVectorL (k + (m + 2)) (base E s.1) :=
  have e := fun {L} (E : T.Data L) ↦ exists_base_topLegChoice h hπ hB hBP hall T hp hg hax
    (fun z ↦ (topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m)
      (p := p) hp (fun _ ↦ 1) z)
    (topChoiceWalls_map h hπ hB hBP hall T hp hg hax u v)
    (isPlanePlaced_topChoiceWalls h hπ hB hBP hall T hp hg hax u v hu)
    (frameGraph_topChoiceWalls_mem h hπ hB hBP hall T hp hg hax u v hu) E
  ⟨fun E ↦ (e E).choose, fun E ↦ (e E).choose_spec.1, fun E ↦ (e E).choose_spec.2⟩

variable (Nn : NormalNumbers T) (K : CoordinateFactors k (m + 1) T)
  (base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ)
  (hbase : ∀ {L} (E : T.Data L), ContDiff ℝ ∞ (base E))
  (hpoint : ∀ {L} (E : T.Data L) (s : ExtSimplex L.unop.len),
    (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice.point E s =
      euclidVectorL (k + (m + 2)) (base E s.1))

/-- **Their weighted normalising zooms stay** in the part. -/
theorem weightedZoom_topWallsChoice_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (E : T.Data L) :
    (Nn.weightedZoom K (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice
      base hbase hpoint).labelled w E ∈
        (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d).obj L := by
  refine FrameChoice.weightedZoom_ofTopFrameData_mem h hBP hB hall hπ
    (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
    (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))
    (fun z ↦ isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z)
    hax hp hg _ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) Nn K base hbase hpoint
    (fun E s ↦ ?_) w E
  intro z F Y hY c hc
  exact mem_boundSet_topBirthLeg h hπ hB hBP hall T hp hg hax z s
    (J := (topChoiceStarts h hπ hB hBP hall T hp hg hax).wallsAt u v hax (Nat.le_add_left 1 m)
      (p := p) hp (fun _ ↦ 1) z)
    (by simp [topLegStarts, StraightStarts.ofTopFrameData, StraightStarts.wallsAt, outIntervals])
    (by simp [topLegStarts, StraightStarts.ofTopFrameData, StraightStarts.wallsAt, outIntervals])
    hY hc

/-- **At the top axis the squeeze reaches the zoomed straight graphs over the walls.** -/
theorem isReached_topWallsFront :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      ((Nn.weightedZoom K (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice
        base hbase hpoint).toGraphChoice
          (weightedZoom_topWallsChoice_mem h hπ hB hBP hall T hp hg hax u v hu Nn K base hbase
            hpoint)).stage :=
  isReached_topLegFront_walls h hπ hB hBP hall T hp hg hax u v hu
    (frameGraph_topChoiceWalls_mem h hπ hB hBP hall T hp hg hax u v hu) Nn K base hbase hpoint _

end TangleGeneral.Higher

end
