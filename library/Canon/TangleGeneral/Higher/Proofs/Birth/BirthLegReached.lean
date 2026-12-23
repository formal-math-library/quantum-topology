import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegBound
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegMem

/-!
# The straight move of the new leg of the births

At the data of the leg, with the margins of the leg, the frames over the walls are a choice of
frames whose straight move the squeeze reaches.

## Main definitions

* `TangleGeneral.Higher.birthLegFrames`: **the choice of frames.**

## Main results

* `TangleGeneral.Higher.isReached_birthLegFrames`: **the straight move is reached.**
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
  (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let S := birthLegStarts h hn hπ hB hBP hall T hg hax hi
      (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T flat hflat z hax hg hi)
      (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s)
    (S.frame z).endReach (S.intervals z) s ≤ u.value z s)

/-- **The frames of the data of the leg over the walls.** -/
def birthLegFrames :
    FrameChoice T ax fun E ↦
      birthSlopeAt ax hi (birthLegData h hn hπ hB hBP hall (T.toSimplex E)) g :=
  let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
  let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
  FrameChoice.ofFrameData T
    (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)) hn
    (birthLegMark h hn hπ hB hBP hall flat hflat)
    (fun f z s ↦ birthLegMark_map h hn hπ hB hBP hall flat hflat f z s)
    (birthLegWalls h hn hπ hB hBP hall T hg hax hi
      (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T flat hflat z hax hg hi)
      (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s) u v)
    (birthLegWalls_map h hn hπ hB hBP hall T hg hax hi _ _
      (fun z s ↦ birthLegProfile_eq_foldValue h hn hπ hB hBP hall T flat hflat z s) u v)
    (markTwistAction k n)
    (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T flat hflat z hax hg hi)
    (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s) hax
    (isPlanePlaced_birthLegWalls h hn hπ hB hBP hall T hg hax hi _ _
      (fun z s ↦ birthLegProfile_eq_foldValue h hn hπ hB hBP hall T flat hflat z s) u v hu)
    (frameGraph_birthLegWalls_mem h hn hπ hB hBP hall T hg hax hi _ _
      (fun z s ↦ birthLegProfile_eq_foldValue h hn hπ hB hBP hall T flat hflat z s)
      (fun z s _ _ _ ht hY hc c₀ μ₀ ↦
        mem_boundSet_birthLeg h hn hπ hB hBP hall T z hax hg hi s ht hY hc c₀ μ₀) u v hu)

/-- **Below the top axis the squeeze reaches their straight move.** -/
theorem isReached_birthLegFrames :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      (birthLegFrames h hn hπ hB hBP hall T hg hax hi u v hu).straightStage :=
  isReached_straightStage_wallsMem h hn hπ hB hBP hall T hg hax hi
    (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T _ _ z hax hg hi)
    (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall _ _ z f s)
    (fun z s ↦ birthLegProfile_eq_foldValue h hn hπ hB hBP hall T _ _ z s)
    (fun z s _ _ _ ht hY hc c₀ μ₀ ↦
      mem_boundSet_birthLeg h hn hπ hB hBP hall T z hax hg hi s ht hY hc c₀ μ₀) u v hu

end TangleGeneral.Higher

end
