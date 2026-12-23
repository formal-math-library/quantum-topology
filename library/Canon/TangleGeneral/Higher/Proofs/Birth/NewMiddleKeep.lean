import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenSqueezedStage
import Canon.TangleGeneral.Higher.Proofs.Birth.RowNarrow
import Canon.TangleGeneral.Higher.Proofs.Birth.SqueezeAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.StepLegs

/-!
# Stages of the new leg keep the new middle

A formed star of the part at the births is new in the middle exactly when it is in the middle and
not old, as it then has one new point.  So flattening and the contraction across the axis, which
keep these classes, keep the new middle.  Equal new points keep it too, so the inner intervals and
the squeeze deform data of the new middle of the part.

## Main results

* `TangleGeneral.Higher.mem_newPart_iff_new_middle`: **the new middle of formed stars.**
* `TangleGeneral.Higher.mem_newPart_flattenedImage`: **flattened images are new in the middle.**
* `TangleGeneral.Higher.isBirthSubpart_inf_newPart`: **equal new points keep the new middle.**
* `TangleGeneral.Higher.IsNarrowing.mem_newPart_narrowed`: **narrowed rows.**
* `TangleGeneral.Higher.mem_inf_newPart_acrossImage`: **the contraction across the axis.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart vertexRamp)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
variable {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)

section Criterion

variable (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
include hBP

/-- **The new middle of formed stars**: the families of the middle which are not old. -/
theorem mem_newPart_iff_new_middle {L : SimplexCategoryᵒᵖ}
    {z : ((markedTangles π (Mark k n)).obj d).obj L}
    (hz : z ∈ (birthPart π p Q B IsStarMember d).obj L) :
    z ∈ (newPart h.mem_of_simplicial d).obj L ↔
      (markedSub (middleCondition k n ((p : ℕ) + 1)) π).Mem z ∧
        ¬ (markedSub (filtrationCondition k n ((p : ℕ) + 1)) π).Mem z := by
  rw [← unmarked_newMarking_filtrationCondition]
  exact and_congr_left' ⟨fun hU ↦ hU.1,
    fun hm ↦ mem_oneNewSub_of_formed z hz.1.1 hm hP (hBP z hz.1.2)⟩

include hn hall in
/-- **Flattened images in the part are new in the middle** where the first map is. -/
theorem mem_newPart_flattenedImage
    {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
    (r : (Z : SSet) ⟶ (markedTangles π (Mark k n)).obj d)
    (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
    (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
    (Λ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
      (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hΛ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      ContDiff ℝ ∞ (Λ z))
    (h0 : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) y,
      0 ≤ Λ z y)
    (e : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hR : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      IsShiftRoom (hfold z).some (e z) (Λ z))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L)
    (hr : r.app L z ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hmem : flattenedImage r hfold hn hcharts Λ hΛ h0 e hR (markTwistAction k n) w z ∈
      (birthPart π p Q B IsStarMember d).obj L)
    (hdesc : ∀ s, ∀ a ∈ Icc (0 : ℝ) (Λ z s.1), (∃ X ∈ (hfold z).some.toProfile.foldSet s,
        deriv (fun Y ↦ (hfold z).some.toProfile.profile (Y, s)) X < 0) →
      ∃ Y ∈ Ioo ((squeezedEnd _ (hfold z).some (axisDir k n)).a 0 s)
          ((squeezedEnd _ (hfold z).some (axisDir k n)).b (Fin.last _) s),
        (hfold z).some.shiftedProfile (e z) a s Y ∈
            Ioo ((squeezedEnd _ (hfold z).some (Fin.last (k + n))).a 0 s)
              ((squeezedEnd _ (hfold z).some (Fin.last (k + n))).b (Fin.last _) s) ∧
          deriv ((hfold z).some.shiftedProfile (e z) a s) Y < 0)
    (hnew : r.app L z ∈ (newPart h.mem_of_simplicial d).obj L) :
    flattenedImage r hfold hn hcharts Λ hΛ h0 e hR (markTwistAction k n) w z ∈
      (newPart h.mem_of_simplicial d).obj L :=
  (mem_newPart_iff_new_middle h hBP hmem).2
    (new_middle_flattenSqueezed (r.app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) (hfold z).some hn
        (hcharts z) ((Generation.contDiff_vertexRamp w).mul (hΛ z))
        (fun y ↦ mul_nonneg (Generation.vertexRamp_mem w y).1 (h0 z y))
        ((hR z).mono fun s ↦
          mul_le_of_le_one_left (h0 z s.1) (Generation.vertexRamp_mem w s.1).2)
        (hall _ hr.1.2) (hall _ hmem.1.2)
        (fun s ↦ hdesc s _ ⟨mul_nonneg (Generation.vertexRamp_mem w s.1).1 (h0 z s.1),
          mul_le_of_le_one_left (h0 z s.1) (Generation.vertexRamp_mem w s.1).2⟩)
      ((mem_newPart_iff_new_middle h hBP hr).1 hnew))

end Criterion

include hn hBP in
/-- **Narrowed families are new in the middle** where the families are. -/
theorem IsNarrowing.mem_newPart_narrowed {L : SimplexCategoryᵒᵖ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len}
    {c : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex L.unop.len → ℝ}
    (hN : IsNarrowing p σ.toPBordSimplex c g R) (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
    (hR : ExtSimplex.IsSmooth R)
    (hmem : hN.narrowed hc hR ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hσ : σ ∈ (newPart h.mem_of_simplicial d).obj L) :
    hN.narrowed hc hR ∈ (newPart h.mem_of_simplicial d).obj L :=
  mem_newPart_oneNewSub (isGoodOffHorizontal_classCondition _ _) h (hBP _ hmem.1.2)
    (fun _ y s ↦ isPoint_cutDown_iff σ _ (hN.boxFamily_subset hc hR) (hN.cut_submersive hc hR)
      (fun _ _ hp ↦ hN.mem_boxFamily_of_isFoldTangent hc hR hn hp.1
        fun v hv u hu ↦ by simp [hp.2 v hv, hp.2 u hu]) y s) hσ

include hBP in
/-- **The new middle of the part at the births is closed under equal new points.** -/
theorem isBirthSubpart_inf_newPart :
    IsBirthSubpart π p Q B (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d) where
  le := inf_le_left
  mem_of_points _ _ _ hz hz' hpt :=
    ⟨hz', mem_newPart_oneNewSub (isGoodOffHorizontal_classCondition _ _) h (hBP _ hz'.1.2) hpt hz.2⟩

include hBP in
/-- **Families contracted across the axis from the new middle are in it**, where they are in the
part at the births. -/
theorem mem_inf_newPart_acrossImage (hB : memberwiseSub (HasBirthFormNear p Q)
      (fun g _ h ↦ h.restrict g) ≤ B)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (S : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet))
    (last : S.Stage)
    (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
      HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) s))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L)
    (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L),
      HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
        (acrossScale w)
        (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) S hn last hform z))
    (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L),
      MissesVertical p ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
        (acrossScale w)
        (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) S hn last hform z))
    (hmem : acrossImage (squeezeAgainMap S last) hn
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) S hn last hform)
      (isAcrossRoom_acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) S hn last hform)
      hcut hmiss w z ∈ (birthPart π p Q B IsStarMember d).obj L) :
    acrossImage (squeezeAgainMap S last) hn
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) S hn last hform)
      (isAcrossRoom_acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) S hn last hform)
      hcut hmiss w z ∈
        (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  have hZ := isBirthSubpart_inf_newPart (d := d) (Q := Q) h hBP
  let σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len := (squeezeAgainMap S last).app L z
  let C : FoldStar σ.toPBordSimplex :=
    (nonempty_foldStar_squeezeAgainMap hZ S hn last hform z).some
  have hsq := squeezeFold_squeezeAgainMap_mem hB hZ S hn last hform (fun _ ↦ 1) z C
  refine ⟨hmem, (mem_newPart_iff_new_middle h hBP hmem).2
    ((new_middle_acrossFamily_iff C hn
      (hasMemberCharts_of_hasBirthForm σ (hasBirthForm_squeezeAgainMap S last hform z))
      (isAcrossRoom_acrossAgainIntervals hZ S hn last hform z) (contDiff_acrossScale w)
      (fun t ↦ acrossScale_mem w t.1) (hcut w z) (hmiss w z) (hall _ hsq.1.1.2)
      (hall _ hmem.1.2)).2 ((mem_newPart_iff_new_middle h hBP hsq.1).1 hsq.2))⟩

end TangleGeneral.Higher

end
