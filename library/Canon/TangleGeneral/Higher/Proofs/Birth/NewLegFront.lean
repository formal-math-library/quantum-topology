import Canon.TangleGeneral.Higher.Proofs.Birth.LegNarrow
import Canon.TangleGeneral.Higher.Proofs.Birth.MissesNarrowed

/-!
# The front of the new leg of the births

The halved squeeze again after the shrink has the centres and the rate of the leg as a choice to
narrow the rows by, and at this choice the families contract across the axis with their cuts and
labels.  So from the squeeze the front of the new leg reaches the contraction across the axis,
given only the margins by which it flattens.

## Main definitions

* `TangleGeneral.Higher.birthLegChoice`: the choice at the end of the halving.
* `TangleGeneral.Higher.birthLegAcrossStage`: the contraction across the axis at this choice.

## Main results

* `TangleGeneral.Higher.isReached_birthLegAcrossStage`: **it is reached from the squeeze.**
* `TangleGeneral.Higher.hasBirthForm_birthLegAcrossStage`: **with the form.**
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

/-- **The centres and the rate of the leg** as the choice to narrow the rows by at the end of the
halving. -/
def birthLegChoice :
    NarrowChoice (stageEnd T (birthHalveStage h hn hπ hB hBP hall T flat hflat)) p :=
  legNarrowChoice (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _)
    (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat T hB
    (isBirthSubpart_inf_newPart h hBP)
    (fun w z ↦ shrinkImage_birthNewMap_mem h hn hBP hall hπ hB (SimplexData.self _) flat hflat w z)
    (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat)

/-- **Narrowing at this choice and contracting across the axis.** -/
def birthLegAcrossStage : T.Stage :=
  birthAcrossStage h hn hπ hB hBP hall (birthHalveStage h hn hπ hB hBP hall T flat hflat)
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
    (birthLegChoice h hn hπ hB hBP hall T flat hflat)
    (fun w z ↦ hasAcrossCuts_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (fun w z ↦ missesVertical_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)

/-- **It is reached from the squeeze.** -/
theorem isReached_birthLegAcrossStage :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ (isOpenCondition_isPairClass g j) hB hn
        (isGoodOffHorizontal_classCondition _ _) hBP h T)
      (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat) :=
  isReached_birthAcrossStage h hn hπ hB hBP hall _
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
    (birthLegChoice h hn hπ hB hBP hall T flat hflat)
    (fun w z ↦ hasAcrossCuts_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (fun w z ↦ missesVertical_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (isReached_birthHalveStage h hn hπ hB hBP hall T flat hflat)

/-- **Its members have the form**, at every weight. -/
theorem hasBirthForm_birthLegAcrossStage {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (D : T.Data L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p (IsPairClass g j) (simplexMembers
      ((T.toSimplex ((birthLegAcrossStage h hn hπ hB hBP hall T flat hflat).deform
        w D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s) :=
  hasBirthForm_birthAcrossStage h hn hπ hB hBP hall _
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
    (birthLegChoice h hn hπ hB hBP hall T flat hflat)
    (fun w z ↦ hasAcrossCuts_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (fun w z ↦ missesVertical_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z) w D s

end TangleGeneral.Higher

end
