import Canon.TangleGeneral.Higher.Proofs.Birth.FrameReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsPlaced
import Canon.TangleGeneral.Higher.Proofs.Meets.LegTargets
import Canon.TangleGeneral.Higher.Proofs.Meets.LegWallNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetStarts

/-!
# The walls at the corners on the leg of a meet

The move of the marks ends at the graphs of the frames over the squeezed spans, so the intervals of
the starts of the leg are about the points over the centres on the sides on which those of the
start of the slot of a datum are about the origin.  The intervals are those of the straight starts
of the leg, read on the families with moved marks.

## Main results

* `TangleGeneral.Higher.frameGraph_eq_movedImage`: graphs of frames as families with moved marks.
* `TangleGeneral.Higher.sideOf_startPoint_birthLeg`: **the sides of the starts of the leg.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart OffBoundary)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Move

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}

/-- **The graph of a frame at the end of the contraction along the axis is the family with moved
marks**, when it takes its labels from the points over the centres. -/
theorem frameGraph_eq_movedImage (hn : 1 ≤ n) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
    (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n)))).obj d)
    (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
    (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
    (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
    (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
    (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
    {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) {ι : Type} [Fintype ι]
    {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i L.unop.len} (hF : IsStraightFrame R F)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) (J z))
    (he : IsAlongEnd p (LabelledSimplex.toPBordSimplex (r.app L z)) (ζ z) F.centre F.plane
      (F.timedHeight ax fun _ ↦ 0) (J z))
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ s, o s ∈ fibre (markedFamily r b z).M s)
    (hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane (F.plane s.1) ax
      (pathStart (markProj π (Mark k n)) ((markedFamily r b z).label ⟨(o s, s), ho s⟩)))
    (hsrc : ∀ s : ExtSimplex L.unop.len, o s = euclid 0 _ ((0 : Fin 0 → ℝ),
      foldPoint (LabelledSimplex.toPBordSimplex (r.app L z)) (ζ z s.1, s))) :
    frameGraph hF hJ (markTwistAction k n) (markedFamily r b z) o ho hU =
      movedImage r (markTwistAction k n) hn J ζ hζ hroom hcut b (fun _ ↦ 1) z := by
  obtain rfl : ax = (⟨k + n - 1, Nat.sub_lt (Nat.add_pos_right k hn) one_pos⟩ : Fin (k + n)) :=
    Fin.ext (by simp; omega)
  exact (alongLabelled_eq_planeGraphLabelled hn (hroom z).centre (markTwistAction k n)
    (ρ := markedFamily r b z) he _ _ _ _ _ _ _ _ (fun s ↦ alongScale_one s)
    (hU := fun q ↦ hU q.1.2) hsrc).symm

end Move

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 1 + 1))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ m + 1) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 1 + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))
  (hi : (p : ℕ) + 1 ≤ (m + 1))
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {prof : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (hdata : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    IsFrameData ax hi g p ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))).app L z)
      (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) z) (D z) (prof z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    D ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      D z (ExtSimplex.map f.unop.toOrderHom s) ∧
    (∀ Y, prof ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) (Y, s.1) =
      prof z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
    μ ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hprof : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
    let last := birthLegAcrossStage h hn hπ hB hBP hall T
      (birthLegFlat h hn hπ hB hBP hall hg hax hi)
      (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T _
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) fun _ ↦ 1) z
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)
    ∀ Y ∈ Ioo ((J (axisDir k (m + 1))).a 0 s) ((J (axisDir k (m + 1))).b (Fin.last _) s),
      Y ∈ foldSet σ s ∧ prof z (Y, s.1) = foldValue σ (Y, s))

include hdata hnat hprof in
/-- **The intervals of a start of the leg are on the sides of the slot of its datum.** -/
theorem sideOf_startPoint_birthLeg {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (r : Fin (k + (m + 1 + 1))) :
    sideOf (((birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).frame z).startPoint ax r)
        ((birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).intervals z r) =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ))
        (startIntervals
          (((h.middleSlot (birthPart π p (IsPairClass g p) B IsStarMember d)).app L z :
          OffBoundary (HigherCat.cellIndex (k + (m + 1 + 1)) (k + (m + 1 + 1))) d)).1 r) := by
  have hT := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hprof z
  let zero : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet :=
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
  have hJ := (birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).isPlanePlaced_intervals
    zero zero hax hn (p := p) rfl hT z
  obtain ⟨E, rfl⟩ : ∃ E, T.toSimplex E = z := ⟨T.choose z, T.toSimplex_choose z⟩
  have hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi (d := d)
  have hζ := isFoldInflection_birthLegCentre h hn hπ hB hBP hall T _ hflat (T.toSimplex E)
  refine IsStraightStart.sideOf_startPoint_of_isReached hπ (isOpenCondition_isPairClass g p) hB hn
    (isGoodOffHorizontal_classCondition _ _) hBP h
    (isReached_birthLegMarkStage h hn hπ hB hBP hall T _ hflat
      (fun _ z s Λ hΛ ↦ (birthLegFlat_le h hn hπ hB hBP hall hg hax hi z s Λ hΛ).1)
      (birthLegMark h hn hπ hB hBP hall _ hflat)
      (birthLegMark_map h hn hπ hB hBP hall _ hflat)
      (hasBirthFormNear_birthLegMovedImage h hn hπ hB hBP hall T _ hflat
        (birthLegFlat_le h hn hπ hB hBP hall hg hax hi)))
    (hT (T.toSimplex E))
    ((birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).isStraightFrame (T.toSimplex E))
    hax rfl ((birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).reads (T.toSimplex E))
    ((birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat).continuous (T.toSimplex E)) hJ
    (α := markTwistAction k (m + 1))
    (ρ := markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T _ hflat))
      (birthLegMark h hn hπ hB hBP hall _ hflat) (T.toSimplex E))
    (o := inflectionSource hn (hdata (T.toSimplex E)).hasMemberCharts
      (hdata (T.toSimplex E)).exists_inflection)
    (ho := inflectionSource_mem hn (hdata (T.toSimplex E)).hasMemberCharts
      (hdata (T.toSimplex E)).exists_inflection)
    (hU := (hdata (T.toSimplex E)).isSource hn hax) E ?_ r
  refine (congrArg Subtype.val (T.toSimplex_choose _)).trans ?_
  exact (frameGraph_eq_movedImage hn hax _ _ _
    (fun z ↦ contDiff_legInflection
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
    (fun z ↦ (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T _ hflat z).1)
    (fun w z ↦ ((alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T _ hflat z).2 w).1)
    _ (T.toSimplex E)
    ((hdata (T.toSimplex E)).isStraightFrame hn) hJ
    ((hdata (T.toSimplex E)).isAlongEnd hn hax hζ (hprof (T.toSimplex E)))
    (inflectionSource hn (hdata _).hasMemberCharts (hdata _).exists_inflection)
    (inflectionSource_mem hn (hdata _).hasMemberCharts (hdata _).exists_inflection)
    ((hdata _).isSource hn hax)
    fun s ↦ inflectionSource_eq hn (hdata _).hasMemberCharts (hdata _).exists_inflection
      (hζ s)).symm

end TangleGeneral.Higher

end
