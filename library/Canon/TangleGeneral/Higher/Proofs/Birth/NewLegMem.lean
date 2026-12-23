import Canon.TangleGeneral.Higher.Proofs.Birth.FrameReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegStartGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsMem
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsPlaced

/-!
# The new leg reaches the straight move over the walls

The graphs of the frames of the data of the new leg over the squeezed spans are the families with
moved marks, so they are in the new part at the births.  On the way out to the walls and at all
times over them second derivatives over the magnification are allowed for the data, as the values
stay between the levels of the squeezed windows, so the graphs stay in the part.  Hence the
squeeze reaches the straight move over the walls.

## Main results

* `TangleGeneral.Higher.frameGraph_acrossAgain_mem`: the start is in the part.
* `TangleGeneral.Higher.frameGraph_wallsAt_birthLeg_mem`: **walls out stay in it.**
* `TangleGeneral.Higher.frameGraph_birthLegWalls_mem`: **the straight move stays in it.**
* `TangleGeneral.Higher.isReached_straightStage_wallsMem`: **it is reached.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
  (hi : (p : ℕ) + 1 ≤ n)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k n}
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
    ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      Y ∈ foldSet σ s ∧ prof z (Y, s.1) = foldValue σ (Y, s))
  (hbd : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len)
    (t Y c : ℝ),
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) fun _ ↦ 1) z
    t ∈ Icc (0 : ℝ) 1 →
    (1 - t) * prof z (Y, s.1) + t * modelProfile (prof z) (Y, s.1) ∈
      Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s) →
    c ∈ uIcc 0 (deriv (deriv fun W ↦
      (1 - t) * prof z (W, s.1) + t * modelProfile (prof z) (W, s.1)) Y) →
    ∀ c₀ μ₀, (s, c / μ z s) ∈ (birthFrame ax hi (D z) (birthSlopeAt ax hi (D z) g) c₀ μ₀).boundSet
      ax g (fun s ↦ (D z s).covectorRead ax hi) fun s ↦ (D z s).mark.2.2)

include hπ hB hBP hall hprof in
/-- **Over the squeezed spans the graphs of the frames are in the part**: they are the families
with moved marks. -/
theorem frameGraph_acrossAgain_mem {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (hJ : let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
      IsPlanePlaced (S.frame z).centre (S.frame z).plane ((S.frame z).timedHeight ax fun _ ↦ 0)
        (S.intervals z)) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    frameGraph ((hdata z).isStraightFrame hn) hJ (markTwistAction k n)
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat))
        (birthLegMark h hn hπ hB hBP hall flat hflat) z)
      (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      ((hdata z).isSource hn hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  intro flat hflat
  have hζ := isFoldInflection_birthLegCentre h hn hπ hB hBP hall T flat hflat z
  exact frameGraph_birthLegMark_mem h hn hπ hB hBP hall T flat hflat
    (birthLegFlat_le h hn hπ hB hBP hall hg hax hi) ((hdata z).isStraightFrame hn) hax z
    ((hdata z).isAlongEnd hn hax hζ (hprof z)) hJ rfl _ _ _ fun s ↦
      inflectionSource_eq hn (hdata z).hasMemberCharts (hdata z).exists_inflection (hζ s)

include hπ hB hBP hall hnat hbd in
/-- On intervals with the levels of the squeezed windows the graphs have charts with data. -/
theorem exists_hasMemberAxisData_birthLeg {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hlast : let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
      J (Fin.last (k + n)) = S.intervals z (Fin.last (k + n)))
    {w : Fin (L.unop.len + 1) → ℝ}
    (hJ : let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
      IsPlanePlaced (S.frame z).centre (S.frame z).plane ((S.frame z).timedHeight ax w) J)
    (s : ExtSimplex L.unop.len) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let ν := frameGraph ((hdata z).isStraightFrame hn) hJ (markTwistAction k n)
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat))
        (birthLegMark h hn hπ hB hBP hall flat hflat) z)
      (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      ((hdata z).isSource hn hax)
    ∃ dom φ G sh, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers ν s) dom φ G := by
  intro flat hflat ν
  refine (hdata z).exists_hasMemberAxisData hn hax hg rfl hJ s fun Y hY c hc ↦ ?_
  have hY' := hY (Fin.last (k + n))
  simp only [StraightFrame.axisPoint] at hY'
  erw [Fin.snoc_last] at hY'
  rw [hlast] at hY'
  exact hbd z s _ Y c (pieceClock_mem 2 _) hY' hc _ _

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

include hπ hB hBP hall hprof hbd in
/-- **On the way out to the walls they are in the part.** -/
theorem frameGraph_wallsAt_birthLeg_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (hJ : let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
      IsPlanePlaced (S.frame z).centre (S.frame z).plane ((S.frame z).timedHeight ax fun _ ↦ 0)
        (S.wallsAt u v hax hn (p := p) rfl w z)) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    frameGraph ((hdata z).isStraightFrame hn) hJ (markTwistAction k n)
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat))
        (birthLegMark h hn hπ hB hBP hall flat hflat) z)
      (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      ((hdata z).isSource hn hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  intro flat hflat
  let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
  have hT := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hprof z
  have hJ₀ := S.isPlanePlaced_intervals u v hax hn (p := p) rfl hT z
  refine S.frameGraph_wallsAt_mem u v hax hn rfl h hπ hB hBP hall hT z rfl
    ((hdata z).isStraightFrame hn) _ _ _ hJ₀
    (frameGraph_acrossAgain_mem h hn hπ hB hBP hall T hg hax hi hdata hnat hprof z hJ₀) w hJ
    (exists_hasMemberAxisData_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hnat hbd z ?_ hJ)
  simp [StraightStarts.wallsAt, outIntervals]

variable (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
    (S.frame z).endReach (S.intervals z) s ≤ u.value z s)

include hπ hB hBP hall hprof hbd hu in
/-- **Over the walls the straight move stays in the part.** -/
theorem frameGraph_birthLegWalls_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    frameGraph ((hdata z).isStraightFrame hn)
      (isPlanePlaced_birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v hu w z)
      (markTwistAction k n)
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat))
        (birthLegMark h hn hπ hB hBP hall flat hflat) z)
      (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      ((hdata z).isSource hn hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  intro flat hflat
  let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi hdata hnat
  have hT := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_birthLeg h hn hπ hB hBP hall T hg hax hi hdata hprof z
  obtain ⟨t, t', g₁, g₂, hμ, hν, hgap, hwin, hv, hv'⟩ :=
    S.exists_isStraightFold_walls u v hax hn (p := p) rfl hT hu z
  have hJ₀ := isPlanePlaced_birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat
    hprof u v hu (fun _ ↦ 0) z
  refine (hdata z).frameGraph_mem_inf_newPart h hBP hn hax hg rfl hB hall hπ _ hJ₀
    (frameGraph_wallsAt_birthLeg_mem h hn hπ hB hBP hall T hg hax hi hdata hnat hprof hbd u v
      (fun _ ↦ 1) z hJ₀)
    hμ hν hgap hwin hv hv' (S.axisPoint_mem_walls u v hax hn rfl hT hu z w)
    fun s t ht Y hY c hc ↦ ?_
  simp only [birthLegWalls, StraightStarts.wallsAt, outIntervals, if_true] at hY
  exact hbd z s t Y c ht hY hc _ _

include hπ hB hBP hall hprof hbd hu in
/-- **Through walls out the squeeze reaches the straight move over the walls.** -/
theorem isReached_straightStage_wallsMem :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let C := FrameChoice.ofFrameData T
      (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)) hn
      (birthLegMark h hn hπ hB hBP hall flat hflat)
      (fun f z s ↦ birthLegMark_map h hn hπ hB hBP hall flat hflat f z s)
      (birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat u v)
      (birthLegWalls_map h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v)
      (markTwistAction k n) hdata hnat hax
      (isPlanePlaced_birthLegWalls h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v hu)
      (frameGraph_birthLegWalls_mem h hn hπ hB hBP hall T hg hax hi hdata hnat hprof hbd u v hu)
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      C.straightStage :=
  isReached_straightStage_walls h hn hπ hB hBP hall T hg hax hi hdata hnat hprof u v hu
    (frameGraph_birthLegWalls_mem h hn hπ hB hBP hall T hg hax hi hdata hnat hprof hbd u v hu)
    fun w E hJ ↦ frameGraph_wallsAt_birthLeg_mem h hn hπ hB hBP hall T hg hax hi hdata hnat hprof
      hbd u v w (T.toSimplex E) hJ

end TangleGeneral.Higher

end
