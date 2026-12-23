import Canon.TangleGeneral.Higher.Proofs.Meets.LegWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegWalls

/-!
# The sides of the starts of the chosen frames at the top axis

The move of the marks on the leg at the top axis ends at the graphs of the chosen frames over the
squeezed spans, so the intervals of their starts are about the points over the centres on the sides
on which those of the start of the slot of a datum are about the origin.

## Main results

* `TangleGeneral.Higher.sideOf_startPoint_topChoice`: **the sides are those of the slot.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart OffBoundary)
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

/-- **The intervals of a start of the chosen frames are on the sides of the slot of its datum.** -/
theorem sideOf_startPoint_topChoice {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (r : Fin (k + (m + 2))) :
    sideOf (((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).startPoint ax r)
        ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z r) =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ))
        (startIntervals
          (((h.middleSlot (birthPart π p (IsPairClass g p) B IsStarMember d)).app L z :
          OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1 r) := by
  let hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  let S := topChoiceStarts h hπ hB hBP hall T hp hg hax
  have hT := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_topChoice h hπ hB hBP hall T hp hg hax z
  let zero : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet :=
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
  have hJ := S.isPlanePlaced_intervals zero zero hax hn (p := p) hp hT z
  obtain ⟨E, rfl⟩ : ∃ E, T.toSimplex E = z := ⟨T.choose z, T.toSimplex_choose z⟩
  have hflat := isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax (d := d)
  have hdata := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
    (topLegFlat h hπ hB hBP hall hp hg hax) hflat (T.toSimplex E)
  have hζ := isFoldInflection_birthLegCentre h hn hπ hB hBP hall T _ hflat (T.toSimplex E)
  refine IsStraightStart.sideOf_startPoint_of_isReached hπ (isOpenCondition_isPairClass g p) hB hn
    (isGoodOffHorizontal_classCondition _ _) hBP h
    (isReached_birthLegMarkStage h hn hπ hB hBP hall T _ hflat
      (fun _ z s Λ hΛ ↦ (topLegFlat_spec h hπ hB hBP hall hp hg hax z s Λ hΛ).1)
      (birthLegMark h hn hπ hB hBP hall _ hflat)
      (birthLegMark_map h hn hπ hB hBP hall _ hflat)
      (hasBirthFormNear_birthLegMovedImage h hn hπ hB hBP hall T _ hflat
        (topLegFlat_spec h hπ hB hBP hall hp hg hax)))
    (hT (T.toSimplex E)) (S.isStraightFrame (T.toSimplex E)) hax hp (S.reads (T.toSimplex E))
    (S.continuous (T.toSimplex E)) hJ
    (α := markTwistAction k (m + 1))
    (ρ := markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T _ hflat))
      (birthLegMark h hn hπ hB hBP hall _ hflat) (T.toSimplex E))
    (o := inflectionSource hn hdata.hasMemberCharts hdata.exists_inflection)
    (ho := inflectionSource_mem hn hdata.hasMemberCharts hdata.exists_inflection)
    (hU := hdata.isSource hax) E ?_ r
  refine (congrArg Subtype.val (T.toSimplex_choose _)).trans ?_
  exact (frameGraph_eq_movedImage hn hax _ _ _
    (fun z ↦ contDiff_legInflection
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
    (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T _ hflat z).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T _ hflat z).2 w).1)
    _ (T.toSimplex E) hdata.isStraightFrame hJ
    (hdata.isAlongEnd hax hζ (birthLegProfile_eq_foldValue h hn hπ hB hBP hall T
      (topLegFlat h hπ hB hBP hall hp hg hax) hflat (T.toSimplex E)))
    (inflectionSource hn hdata.hasMemberCharts hdata.exists_inflection)
    (inflectionSource_mem hn hdata.hasMemberCharts hdata.exists_inflection)
    (hdata.isSource hax)
    fun s ↦ inflectionSource_eq hn hdata.hasMemberCharts hdata.exists_inflection (hζ s)).symm

end TangleGeneral.Higher

end
