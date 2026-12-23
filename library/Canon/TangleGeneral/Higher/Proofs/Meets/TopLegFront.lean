import Canon.TangleGeneral.Higher.Proofs.Birth.TopLegFrameData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFront

/-!
# The front of the middle leg at the top axis with the data of the leg

The data at the inflections of the new leg, the cubics and the magnifications are natural data for
the frames of the straight move at the top axis whose profiles are the values along the folds.  So
with intervals in which their frames stay the squeeze reaches the weighted normalising zooms of
these chosen frames.

## Main definitions

* `TangleGeneral.Higher.topLegChoice`: **the chosen frames.**

## Main results

* `TangleGeneral.Higher.exists_base_topLegChoice`: their points are smooth.
* `TangleGeneral.Higher.isReached_topLegFront`: **their zoomed straight graphs are reached.**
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

variable
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    I ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ (I z a).spatial f.unop.toOrderHom)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    let F := topInflectionFrame ax g (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))).app L z))
      (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall z)
      (birthLegProfile h (Nat.le_add_left 1 m) hπ hB hBP hall z)
      (birthLegScale h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    let hdata := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z
    frameGraph hdata.isStraightFrame (hplaced w z) (markTwistAction k (m + 1))
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
          (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
        (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)) z)
      (inflectionSource (Nat.le_add_left 1 m) hdata.hasMemberCharts hdata.exists_inflection)
      (inflectionSource_mem (Nat.le_add_left 1 m) hdata.hasMemberCharts hdata.exists_inflection)
      (hdata.isSource hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)

include hI hmem in
/-- **The chosen frames at the top axis**: those of the data at the inflections of the leg, with
given natural intervals in which they are placed and keep the part. -/
def topLegChoice : FrameChoice T ax fun E ↦
    topBirthSlopeAt ax (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall (T.toSimplex E)) g :=
  FrameChoice.ofTopFrameData T
    (squeezeAgainMap T (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)))
    (birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))
    (fun f z s ↦ birthLegMark_map h (Nat.le_add_left 1 m) hπ hB hBP hall
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) f z s)
    I hI (markTwistAction k (m + 1))
    (fun z ↦ isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z)
    (fun f z s ↦ birthLegData_map h (Nat.le_add_left 1 m) hπ hB hBP hall
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z f s)
    hax hplaced hmem

include hI hmem in
/-- Their points have smooth coordinates at all vectors, as the normalising zooms ask. -/
theorem exists_base_topLegChoice {L : SimplexCategoryᵒᵖ} (E : T.Data L) :
    ∃ b : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ, ContDiff ℝ ∞ b ∧
      ∀ s : ExtSimplex L.unop.len,
        (topLegChoice h hπ hB hBP hall T hp hg hax I hI hplaced hmem).toGraphChoice.point E s =
          euclidVectorL (k + (m + 2)) (b s.1) := by
  have hd := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
    (topLegFlat h hπ hB hBP hall hp hg hax)
    (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E)
  obtain ⟨b, hb, e⟩ := hd.hasMemberCharts.isSmooth_foldPoint_inflection (Nat.le_add_left 1 m)
    hd.exists_inflection
  refine ⟨b, hb, fun s ↦ ?_⟩
  rw [e]
  refine PiLp.ext fun i ↦ ?_
  rcases i with i | i
  · exact i.elim0
  · rfl

include hI in
/-- **At the top axis the squeeze reaches their weighted normalising zooms**, through a move of
their intervals from those of the contraction along the axis. -/
theorem isReached_topLegFront
    (M : IntervalMove (topLegChoice h hπ hB hBP hall T hp hg hax I hI hplaced hmem).toGraphChoice)
    (hI₀ : ∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 0) E =
      acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T (Nat.le_add_left 1 m) _
        (hasBirthForm_birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
          (topLegFlat h hπ hB hBP hall hp hg hax)
          (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) fun _ ↦ 1) (T.toSimplex E))
    (hI₁ : ∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 1) E =
      (topLegChoice h hπ hB hBP hall T hp hg hax I hI hplaced hmem).intervals E)
    (N : NormalNumbers T) (K : CoordinateFactors k (m + 1) T)
    (base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ)
    (hbase : ∀ {L} (E : T.Data L), ContDiff ℝ ∞ (base E))
    (hpoint : ∀ {L} (E : T.Data L) (s : ExtSimplex L.unop.len),
      (topLegChoice h hπ hB hBP hall T hp hg hax I hI hplaced hmem).toGraphChoice.point E s =
        euclidVectorL (k + (m + 2)) (base E s.1))
    (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : T.Data L),
      (N.weightedZoom K (topLegChoice h hπ hB hBP hall T hp hg hax I hI hplaced hmem).toGraphChoice
        base hbase hpoint).labelled w E ∈
          (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
            newPart h.mem_of_simplicial d).obj L) :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      ((N.weightedZoom K (topLegChoice h hπ hB hBP hall T hp hg hax I hI hplaced hmem).toGraphChoice
        base hbase hpoint).toGraphChoice hzoom).stage :=
  isReached_topFront h hπ hB hBP hall T hp hg hax I hI
    (fun z ↦ isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
      (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z)
    (fun f z s ↦ birthLegData_map h (Nat.le_add_left 1 m) hπ hB hBP hall
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z f s)
    hplaced hmem
    (fun z s ↦ birthLegProfile_eq_foldValue h (Nat.le_add_left 1 m) hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z s)
    M hI₀ hI₁ N K base hbase hpoint hzoom

end TangleGeneral.Higher

end
