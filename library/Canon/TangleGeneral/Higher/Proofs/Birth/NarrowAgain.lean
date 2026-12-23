import Canon.TangleGeneral.Higher.Proofs.Birth.NarrowStage

/-!
# Narrowing the rows after a stage at the births

Let a part lie in the part at the births and hold, with a tangle, each tangle of that part with the
same new points.  At the end of a stage whose members have the form, a choice of centres and rates
narrows the rows.  This stays in the part, starts at the end of the stage and ends with members
which have the form.

## Main definitions

* `TangleGeneral.Higher.stageEnd`: the end of a stage as a map.
* `TangleGeneral.Higher.narrowAgainStage`: the narrowing from there.

## Main results

* `TangleGeneral.Higher.toSimplex_narrowAgainStage_zero`: the join.
* `TangleGeneral.Higher.hasBirthForm_narrowAgainStage`: the forms.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} (S : SimplexData (Z : SSet))
  (last : S.Stage)

/-- **The end of a stage**, as a map to the marked tangles. -/
def stageEnd : (Z : SSet) ⟶ (markedTangles π (Mark k n)).obj d :=
  last.map 1 ≫ Z.ι

/-- It is computed by any data. -/
theorem stageEnd_app {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (stageEnd S last).app L (S.toSimplex D) =
      (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :=
  congrArg Subtype.val (last.deformed_eq rfl fun _ ↦ 1)

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B) (hn : 1 ≤ n)
  (hZ : Z ≤ birthPart π p Q B IsStarMember d)
  (hclosed : ∀ {L : SimplexCategoryᵒᵖ} {z z' : ((markedTangles π (Mark k n)).obj d).obj L},
    z ∈ Z.obj L → z' ∈ (birthPart π p Q B IsStarMember d).obj L →
      (∀ (G : MarkCondition k (n + 1) (Mark k n)) y s,
        (newMarking π G).IsPoint z' y s ↔ (newMarking π G).IsPoint z y s) → z' ∈ Z.obj L)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (C : NarrowChoice (stageEnd S last) p)

include hform in
/-- The members at the end of the stage have the form. -/
theorem hasBirthForm_stageEnd {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers (reachedFamily (stageEnd S last) z) s) := by
  rw [← S.toSimplex_choose z, reachedFamily, stageEnd_app]
  exact hform _ s

include hB hn hZ hclosed hform in
/-- The narrowed ends are in the part. -/
theorem narrowed_stageEnd_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) : C.image w z ∈ Z.obj L := by
  have hmem : (stageEnd S last).app L z ∈ Z.obj L := (last.deformed z fun _ ↦ 1).2
  refine hclosed hmem (mem_birthPart_of_le hB _ (fun s ↦ hasBirthFormNear_of_hasBirthForm _ s
      (hasBirthForm_simplexMembers_cutDown (reachedFamily (stageEnd S last) z) _
        ((C.isNarrowing_rateAt w z).boxFamily_subset (C.isSmooth_centre z) (C.isSmooth_rateAt w z))
        ((C.isNarrowing_rateAt w z).cut_submersive (C.isSmooth_centre z) (C.isSmooth_rateAt w z))
        s (hasBirthForm_stageEnd S last hform z s)))
    fun s ↦ (C.isNarrowing_rateAt w z).isStarMember_narrowed_of_charts _ _ hn
      (hasMemberCharts_of_hasBirthForm _ (hasBirthForm_stageEnd S last hform z))
      ((hZ L hmem).2 s)) fun _ y s ↦ C.isPoint_image_iff w z hn y s

/-- **The narrowing after the stage.** -/
def narrowAgainStage : S.Stage :=
  C.stage S (narrowed_stageEnd_mem S last hB hn hZ hclosed hform C)

/-- Its values are the narrowed ends. -/
theorem toSimplex_narrowAgainStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((narrowAgainStage S last hB hn hZ hclosed hform C).deform w D)).1 =
      C.image w (S.toSimplex D) :=
  C.toSimplex_stage S (narrowed_stageEnd_mem S last hB hn hZ hclosed hform C) w D

/-- **It starts at the end of the stage.** -/
theorem toSimplex_narrowAgainStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((narrowAgainStage S last hB hn hZ hclosed hform C).deform (fun _ ↦ 0) D) =
      S.toSimplex (last.deform (fun _ ↦ 1) D) :=
  Subtype.ext ((C.toSimplex_stage_zero S
    (narrowed_stageEnd_mem S last hB hn hZ hclosed hform C) D).trans (stageEnd_app S last D))

/-- **Its members keep the form.** -/
theorem hasBirthForm_narrowAgainStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers
      ((S.toSimplex ((narrowAgainStage S last hB hn hZ hclosed hform C).deform w D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s) := by
  rw [toSimplex_narrowAgainStage]
  exact hasBirthForm_simplexMembers_cutDown (reachedFamily (stageEnd S last) (S.toSimplex D)) _
    ((C.isNarrowing_rateAt w _).boxFamily_subset (C.isSmooth_centre _) (C.isSmooth_rateAt w _))
    ((C.isNarrowing_rateAt w _).cut_submersive (C.isSmooth_centre _) (C.isSmooth_rateAt w _))
    s (hasBirthForm_stageEnd S last hform _ s)

end TangleGeneral.Higher
