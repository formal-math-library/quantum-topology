import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegStartGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsMem
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsPlaced
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameMem
import Canon.TangleGeneral.Higher.Proofs.Birth.TopLegFrameData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegMem

/-!
# Walls out at the top axis keep the new part at the births

At the margins of the top axis the straight graphs of the new leg at the start are the families
with moved marks, so in the new part at the births, and the second derivatives of their profiles
over the magnification are allowed between the levels of the squeezed windows.  Walls out keep
these levels, so on the way to the walls the graphs stay in the new part at the births.

## Main results

* `TangleGeneral.Higher.frameGraph_topLegWallsAt_mem`: **walls out keep the part.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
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

/-- **On the way out to the walls the straight graphs at the start stay in the new part at the
births**, with the data of the leg at the top axis. -/
theorem frameGraph_topLegWallsAt_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
    let flat := topLegFlat h hπ hB hBP hall hp hg hax
    let hflat := isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax
    let r := squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
    let hdata := fun {L : SimplexCategoryᵒᵖ}
      (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
      isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax flat hflat z
    let F := topInflectionFrame ax g (LabelledSimplex.toPBordSimplex (r.app L z))
      (birthLegData h hn hπ hB hBP hall z) (birthLegProfile h hn hπ hB hBP hall z)
      (birthLegScale h hn hπ hB hBP hall flat hflat z)
    ∀ hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
        ((topLegStarts h hπ hB hBP hall T hp hg hax hdata
          (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s)).wallsAt u v hax hn
          (p := p) hp w z),
      frameGraph (hdata z).isStraightFrame hJ (markTwistAction k (m + 1))
          (markedFamily r (birthLegMark h hn hπ hB hBP hall flat hflat) z)
          (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
          (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
          ((hdata z).isSource hax) ∈
        (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d).obj L := by
  intro hn flat hflat r hdata F hJ
  let S := topLegStarts h hπ hB hBP hall T hp hg hax hdata
    fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s
  have hprof := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) ↦
    birthLegProfile_eq_foldValue h hn hπ hB hBP hall T flat hflat z s
  have hS := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_topLeg h hπ hB hBP hall T hp hg hax hdata hprof z
  have hζ := isFoldInflection_birthLegCentre h hn hπ hB hBP hall T flat hflat z
  refine S.frameGraph_wallsAt_mem u v hax hn hp h hπ hB hBP hall hS z rfl _ _ _ _
    (S.isPlanePlaced_intervals u v hax hn hp hS z)
    (frameGraph_birthLegMark_mem h hn hπ hB hBP hall T flat hflat
      (topLegFlat_spec h hπ hB hBP hall hp hg hax) (hdata z).isStraightFrame hax z
      ((hdata z).isAlongEnd hax hζ (hprof z)) _ rfl _ _ _
      fun s ↦ inflectionSource_eq hn (hdata z).hasMemberCharts (hdata z).exists_inflection (hζ s))
    w hJ fun s ↦ (hdata z).exists_hasMemberAxisData hax hg hp hJ s fun Y hY c hc ↦
      mem_boundSet_topBirthLeg h hπ hB hBP hall T hp hg hax z s
        (by simp [topLegStarts, StraightStarts.ofTopFrameData, StraightStarts.wallsAt,
          outIntervals])
        (by simp [topLegStarts, StraightStarts.ofTopFrameData, StraightStarts.wallsAt,
          outIntervals]) hY hc

end TangleGeneral.Higher

end
