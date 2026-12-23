import Canon.TangleGeneral.Higher.Proofs.Birth.EndForms
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach

/-!
# The new leg up to contracting across the axis

After a reached deformation of the new middle of the part at the births whose members have the
form, rows are narrowed by a choice of centres and rates.  Where the cuts and labels then let the
families contract across the axis into the boxes squeezed again, the contracted ones are formed
stars, new in the middle.  So narrowing and contracting continue the new leg, with the form.

## Main definitions

* `TangleGeneral.Higher.birthAcrossStage`: narrowing and contracting across the axis.

## Main results

* `TangleGeneral.Higher.acrossImage_birthSubpart_mem`: **the images stay in the new middle.**
* `TangleGeneral.Higher.isReached_birthAcrossStage`: **it is reached.**
* `TangleGeneral.Higher.hasBirthForm_birthAcrossStage`: **with the form.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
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
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {T : SimplexData (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet}

section Image

variable (last : T.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z))
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    MissesVertical p ((squeezeAgainMap T last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z))

include hπ hB hall in
/-- **Families contracted across the axis stay in the new middle of the part.** -/
theorem acrossImage_birthSubpart_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    acrossImage (squeezeAgainMap T last) hn
        (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform)
        (isAcrossRoom_acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform)
        hcut hmiss w z ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L :=
  mem_inf_newPart_acrossImage h hn hBP hB hall T last hform w z hcut hmiss
    (acrossFamily_mem_birthPart hπ hB _ (hasBirthForm_squeezeAgainMap T last hform z) _ hn
      (isAcrossRoom_acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z)
      (contDiff_acrossScale w) (fun s ↦ acrossScale_mem w s.1) (hcut w z) (hmiss w z))

end Image

variable (last : T.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (C : NarrowChoice (stageEnd T last) p)

/-- **Narrowing the rows** after the deformation. -/
abbrev birthNarrowStage : T.Stage :=
  narrowAgainStage T last hB hn inf_le_left
    (fun hz ↦ (isBirthSubpart_inf_newPart h hBP).mem_of_points hz) hform C

/-- Its members have the form. -/
theorem hasBirthForm_birthNarrowStage {L : SimplexCategoryᵒᵖ} (D : T.Data L)
    (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers
      ((T.toSimplex ((birthNarrowStage h hn hB hBP last hform C).deform (fun _ ↦ 1) D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s) :=
  hasBirthForm_narrowAgainStage T last hB hn inf_le_left
    (fun hz ↦ (isBirthSubpart_inf_newPart h hBP).mem_of_points hz) hform C _ D s

variable
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthNarrowStage h hn hB hBP last hform C)).app L z))
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn
        (birthNarrowStage h hn hB hBP last hform C)
        (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    MissesVertical p ((squeezeAgainMap T (birthNarrowStage h hn hB hBP last hform C)).app L z :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn
        (birthNarrowStage h hn hB hBP last hform C)
        (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) z))

include hπ hall in
/-- **Narrowing and contracting across the axis** into the boxes squeezed again. -/
def birthAcrossStage : T.Stage :=
  acrossAgainStage (isBirthSubpart_inf_newPart h hBP) T hn
    (birthNarrowStage h hn hB hBP last hform C)
    (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) hcut hmiss
    fun w z ↦ acrossImage_birthSubpart_mem h hn hπ hB hBP hall
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C)
      hcut hmiss w z

/-- **It is reached** where the deformation before it is. -/
theorem isReached_birthAcrossStage {f₀ : T.Stage}
    (hlast : SimplexData.Stage.IsReached f₀ last) :
    SimplexData.Stage.IsReached f₀
      (birthAcrossStage h hn hπ hB hBP hall last hform C hcut hmiss) :=
  .acrossAgain hB (isBirthSubpart_inf_newPart h hBP) hn
    (.narrowAgain hB (isBirthSubpart_inf_newPart h hBP) hn hlast hform C)
    (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) hcut hmiss
    fun w z ↦ acrossImage_birthSubpart_mem h hn hπ hB hBP hall
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) hcut hmiss w z

/-- **Its members have the form.** -/
theorem hasBirthForm_birthAcrossStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : T.Data L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers
      ((T.toSimplex ((birthAcrossStage h hn hπ hB hBP hall last hform C hcut hmiss).deform
        w D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s) :=
  hasBirthForm_acrossStage T (squeezeAgainMap T (birthNarrowStage h hn hB hBP last hform C)) hπ hn
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C))
    (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h hBP) T hn
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C))
    (isAcrossRoom_acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C)) hcut hmiss
    (fun w z ↦ acrossImage_birthSubpart_mem h hn hπ hB hBP hall
      (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C) hcut hmiss w z)
    (hasBirthForm_squeezeAgainMap T (birthNarrowStage h hn hB hBP last hform C)
      (hasBirthForm_birthNarrowStage h hn hB hBP last hform C))
    w D s

end TangleGeneral.Higher

end
