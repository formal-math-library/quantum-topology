import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegStart
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkAtNew

/-!
# The new leg up to the boxes in which rows are narrowed

For finitely many slope classes flattening and shrinking keep the new middle of the part at the
births and the forms.  So the new leg goes from the squeeze on to flatten and shrink, to squeeze
again and to halve the intervals, which leads to tangles with the form in the boxes where steep
charts let their rows be narrowed.

## Main definitions

* `TangleGeneral.Higher.birthShrinkStage`: flattening and shrinking from the squeeze.
* `TangleGeneral.Higher.birthHalveStage`: the squeeze again, halved.

## Main results

* `TangleGeneral.Higher.isReached_birthHalveStage`: **it is reached from the squeeze.**
* `TangleGeneral.Higher.hasBirthForm_birthHalveStage`: **with the form.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

/-- **Flattening and shrinking from the squeeze**, on the new middle of the part. -/
def birthShrinkStage : T.Stage :=
  shrinkStage (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _)
    (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat (markTwistAction k n) T
    fun w z ↦ shrinkImage_birthNewMap_mem h hn hBP hall hπ hB (SimplexData.self _) flat hflat w z

/-- It is reached from the squeeze. -/
theorem isReached_birthShrinkStage :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g j) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      (birthShrinkStage h hn hπ hB hBP hall T flat hflat) :=
  SimplexData.Stage.IsReached.shrink h hn hπ (isOpenCondition_isPairClass g j) hB hBP T hall
    flat hflat fun w z ↦
      shrinkImage_birthNewMap_mem h hn hBP hall hπ hB (SimplexData.self _) flat hflat w z

/-- Its members have the form. -/
theorem hasBirthForm_birthShrinkStage {L : SimplexCategoryᵒᵖ} (D : T.Data L)
    (s : ExtSimplex L.unop.len) :
    HasBirthForm p (IsPairClass g j) (simplexMembers
      ((T.toSimplex ((birthShrinkStage h hn hπ hB hBP hall T flat hflat).deform
        (fun _ ↦ 1) D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s) :=
  hasBirthForm_shrinkStage h hn hBP hall hπ hB (SimplexData.self _) flat hflat T _ D s

/-- **The squeeze again after it, halved.** -/
def birthHalveStage : T.Stage :=
  (halveStage T hB hn (isBirthSubpart_inf_newPart h hBP)).after
    (squeezeAgainStage hB (isBirthSubpart_inf_newPart h hBP) T hn
      (birthShrinkStage h hn hπ hB hBP hall T flat hflat)
      (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat))

/-- **It is reached from the squeeze.** -/
theorem isReached_birthHalveStage :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g j) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      (birthHalveStage h hn hπ hB hBP hall T flat hflat) :=
  .halve hB (isBirthSubpart_inf_newPart h hBP) hn
    (.squeezeAgain hB (isBirthSubpart_inf_newPart h hBP) hn
      (isReached_birthShrinkStage h hn hπ hB hBP hall T flat hflat)
      (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat))

/-- **Its members have the form.** -/
theorem hasBirthForm_birthHalveStage {L : SimplexCategoryᵒᵖ} (D : T.Data L)
    (s : ExtSimplex L.unop.len) :
    HasBirthForm p (IsPairClass g j) (simplexMembers
      ((T.toSimplex ((birthHalveStage h hn hπ hB hBP hall T flat hflat).deform
        (fun _ ↦ 1) D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s) :=
  hasBirthForm_halveStage T hB hn (isBirthSubpart_inf_newPart h hBP) _ _ s
    (hasBirthForm_squeezeAgainStage hB (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) _ D s)

end TangleGeneral.Higher

end
