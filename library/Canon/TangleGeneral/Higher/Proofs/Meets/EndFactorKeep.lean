import Canon.TangleGeneral.Higher.Proofs.Birth.DualKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.EndFactorMove
import Canon.TangleGeneral.Higher.Proofs.Meets.DualLowered
import Canon.TangleGeneral.Higher.Proofs.Meets.EndCorners

/-!
# Lowering the factor over the intervals of a meet

Once the intervals of a move of framings to the model of a chosen map are those of a start of the
meet, its graphs at the time one are between walls with any factor at least that of the flat
weights.  So with all these factors they are placed and stay in the new part at the births: the
factor comes down to that of the flat weights.

## Main results

* `TangleGeneral.Higher.IsMeetEndAt.isPlanePlaced_one`: the graphs are placed.
* `TangleGeneral.Higher.IsMeetEndAt.dualGraph_one_mem_inf_newPart`: **the part is kept.**
* `TangleGeneral.Higher.DualBase.dualGraph_withEndFactor_mem_inf_newPart`: **with any such factor.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι}

/-- **In the direction of the axis the intervals are within four times the entry** of the map. -/
theorem meetEndIntervals_axis_le {hone : ∃ a, g a = 1} {L : SimplexCategoryᵒᵖ}
    (z : (meetFrameSet p g : SSet.{0}).obj L) {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    (c : d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) (t : ExtSimplex L.unop.len) :
    -(4 * axisEntry (meetMap p hone (startDir (smoothPoint z t).1))) ≤
        (meetEndIntervals hone z c (Fin.last (k + m)).castSucc).a 0 t ∧
      (meetEndIntervals hone z c (Fin.last (k + m)).castSucc).b (Fin.last _) t ≤
        4 * axisEntry (meetMap p hone (startDir (smoothPoint z t).1)) := by
  obtain ⟨haxis, -, -⟩ := meetEndIntervals_standard hone z c t
    (side := fun i ↦ sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals c i))
    fun _ ↦ rfl
  obtain ⟨⟨hlo, hhi⟩, -⟩ := haxis (Fin.last (k + m)) (by simp; omega)
  set A := axisEntry (meetMap p hone (startDir (smoothPoint z t).1))
  obtain ⟨δ, hA⟩ := exists_isRowPositive_meetMap hone (smoothPoint z t).2
  have hA₀ : 0 < A := hA.axisEntry_pos
  rw [meetValue_eq, squeezeScale, if_pos (isRow_last p), if_pos rfl] at hlo hhi
  rw [le_inv_mul_iff₀ hA₀] at hlo
  rw [inv_mul_le_iff₀ hA₀] at hhi
  exact ⟨le_trans (by linarith) hlo, hhi.trans (by linarith)⟩

/-- Another factor at least that of the flat weights keeps ends at the model of the chosen map. -/
theorem IsMeetEndAt.withEndFactor {hone : ∃ a, g a = 1} {L : SimplexCategoryᵒᵖ}
    {D : DualEnds k (m + 1) (p : ℕ) L.unop.len} {z : (meetFrameSet p g : SSet.{0}).obj L}
    {s : ExtSimplex L.unop.len} (he : IsMeetEndAt hone D z s)
    {f : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hf : 6 * ((m : ℝ) + 2) ≤ f s.1) :
    IsMeetEndAt hone (D.withEndFactor f) z s :=
  { he with factor := hf }

/-- **Its profile descends.** -/
theorem IsMeetEndAt.exists_deriv_endProfile_neg {hone : ∃ a, g a = 1} {L : SimplexCategoryᵒᵖ}
    {D : DualEnds k (m + 1) (p : ℕ) L.unop.len} {z : (meetFrameSet p g : SSet.{0}).obj L}
    {s : ExtSimplex L.unop.len} (he : IsMeetEndAt hone D z s) :
    ∃ Y, deriv (fun X ↦ D.endProfile (X, s.1)) Y < 0 := by
  obtain ⟨δ, hA⟩ := exists_isRowPositive_meetMap hone (smoothPoint z s).2
  set a := axisEntry (meetMap p hone (startDir (smoothPoint z s).1))
  refine ⟨0, ?_⟩
  rw [show (fun X ↦ D.endProfile (X, s.1)) =
      fun X ↦ (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, s.1)) (a⁻¹ * X) from
    funext fun X ↦ by rw [he.profile, div_eq_inv_mul],
    deriv_comp_mul_left a⁻¹ (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, s.1)) 0,
    (deriv_pairAxisProfile true (fun _ ↦ 0) s.1 (a⁻¹ * 0)).1, smul_eq_mul]
  have : 0 < a⁻¹ := inv_pos.2 hA.axisEntry_pos
  exact mul_neg_of_pos_of_neg this (by norm_num [TangleGeneral.Generation.chirality])

variable (hp : (p : ℕ) ≤ m) (ha₀ : g a₀ = 1) {L : SimplexCategoryᵒᵖ}
  {D : DualEnds k (m + 1) (p : ℕ) L.unop.len} {z : (meetFrameSet p g : SSet.{0}).obj L}
  (he : ∀ s, IsMeetEndAt ⟨a₀, ha₀⟩ D z s) (h : IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ D)
  {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (c : d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))

omit [Fintype ι] in
include hp ha₀ in
/-- The rows with time of the slopes of the first framing read the coordinates. -/
theorem slopeMatrix_one_reads (b : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1)))
    (_ : (p : ℕ) + 1 ≤ m + 1 + b) (hr : (r : ℕ) = k + (m + 1) + b - ((p : ℕ) + 1))
    (y : Fin (k + (m + 1)) → ℝ) : (slopeMatrix p (g a₀) *ᵥ y) b = y r := by
  rw [ha₀]
  exact slopeMatrix_one_mulVec hp b hr y

include hp he h hax in
/-- **At the time one the graphs over the intervals are placed.** -/
theorem IsMeetEndAt.isPlanePlaced_one :
    IsPlanePlaced (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      ((D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0)
      (meetEndIntervals ⟨a₀, ha₀⟩ z c) := by
  obtain rfl : ax = Fin.last (k + m) := Fin.ext (by simp; omega)
  refine h.isPlanePlaced_of_walled hax (Nat.succ_pos m) (slopeMatrix_one_reads hp ha₀) (p := p)
    (DualEnds.contDiff_moveTime _) (fun s ↦ by simp [StraightFrame.moveTime, acrossScale_one]) _
    fun s ↦ ?_
  have e : (⟨StraightFrame.moveTime (fun _ ↦ 1) s.1,
      by simp [StraightFrame.moveTime, acrossScale_one]⟩ : I) = 1 :=
    Subtype.ext (by simp [StraightFrame.moveTime, acrossScale_one])
  rw [e]
  exact ⟨_, _, (he s).isWalled_meetEndIntervals hp h hax (Nat.succ_pos m)
    (slopeMatrix_one_reads hp ha₀) (congrArg (slopeMatrix p) ha₀) fun _ ↦ rfl⟩

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass g (p : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 1 + 1))
  {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1)))) (fun a ↦ (d.unop a).len) L.unop.len}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 1 + 1))))}
  (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex L.unop.len, Mark k (m + 1)))
  (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k (m + 1)) ≠ 0)
  (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (D.plane u.1) ax
    (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
  (hsrc : ∀ s : ExtSimplex L.unop.len, ∃ a : ℝ, ∀ v,
    (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ y, D.plane s.1 y = y ∧ euclidVectorL (k + (m + 1 + 1)) (slopeLift ax a *ᵥ y) = v)
  (hwt₀ : ∀ s, (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) (hwt₁ : ∀ s, (m₁ s).2.2 = 0)
  (hdesc : ∀ t : ExtSimplex L.unop.len, ∃ Y, deriv (fun X ↦ D.startProfile (X, t.1)) Y < 0)
  (hends : ∀ a, sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals c a) 0 = false ∧
    sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals c a) (Fin.last _) = true)
  (hstart : ∀ s : ExtSimplex L.unop.len, 1 ≤ D.startFactor s.1)

include hp hax he hs hBP hall hle hπ hsrc hwt₀ hwt₁ hdesc hends hstart in
/-- **At the time one the graphs over the intervals are in the new part at the births**, as soon as
the subobject holds the members with forms there. -/
theorem IsMeetEndAt.dualGraph_one_mem_inf_newPart
    (hJ : IsPlanePlaced (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      ((D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0)
      (meetEndIntervals ⟨a₀, ha₀⟩ z c)) :
    dualGraph h (markTwistAction k (m + 1)) hJ
        (changeValues (D.valueMap h ho hv m₁ fun _ ↦ 1) ρ) o ho hU ∈
      (birthPart π p (IsPairClass g (p : ℕ)) B IsStarMember d ⊓
          newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L := by
  obtain rfl : ax = Fin.last (k + m) := Fin.ext (by simp; omega)
  suffices hdata : _ from h.dualGraph_mem_inf_newPart hs hBP hall hπ (Nat.succ_pos m) rfl hax
    (slopeMatrix_one_reads hp ha₀) (fun t ↦ ⟨hdesc t, (he t).exists_deriv_endProfile_neg⟩) hends
    (fun t ↦ ⟨1, imageBudget p (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z t).1)),
      by simp [StraightFrame.moveTime, acrossScale_one],
      (he t).isWalled_meetEndIntervals hp h hax (Nat.succ_pos m)
        (slopeMatrix_one_reads hp ha₀) (congrArg (slopeMatrix p) ha₀) fun _ ↦ rfl⟩)
    hJ (hle _ fun u ↦ by
      obtain ⟨dom, φ, G, sh, hb, hd⟩ := hdata u
      exact hasBirthFormNear_of_memberChart hπ hb hd) hdata
  intro t
  obtain ⟨a, ha⟩ := hsrc t
  obtain ⟨hlo, hhi⟩ := meetEndIntervals_axis_le (hone := ⟨a₀, ha₀⟩) z c t
  refine (he t).exists_hasMemberAxisData_one hp ha₀ ho m₁ h hax hv hJ hU (a := fun _ ↦ a) ha
    (hwt₀ t) (hwt₁ t) hlo hhi (hstart t) ?_
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m]) (he t).factor

namespace DualBase

variable {Q₀ : ((Labelled (r := 0) (e := k) (n := m + 1 + 1)
  (pathStart (markProj π (Mark k (m + 1))))).obj d).Subcomplex}
  {S : SimplexData (Q₀ : SSet)}
  (G : DualBase S ax (fun a ↦ slopeMatrix p (g a)) a₀) (E : S.Data L)
  (hG : ∀ s, IsMeetEndAt ⟨a₀, ha₀⟩ (G.ends E) z s)
  {f : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ u, 0 < f u)
  (hfactor : ∀ s : ExtSimplex L.unop.len, 6 * ((m : ℝ) + 2) ≤ f s.1)

include hs hBP hall hle hπ hp hax hends hG hfactor in
/-- **With any factor at least that of the flat weights the graphs of the family at the time one
over the intervals are in the new part at the births**. -/
theorem dualGraph_withEndFactor_mem_inf_newPart
    (hsrc : ∀ s : ExtSimplex L.unop.len, ∃ a : ℝ, ∀ v,
      (pathStart (markProj π (Mark k (m + 1)))
          ((G.family E).label ⟨(G.point E s, s), G.point_mem E s⟩)).1 v = 0 ↔
        ∃ y, (G.ends E).plane s.1 y = y ∧
          euclidVectorL (k + (m + 1 + 1)) (slopeLift ax a *ᵥ y) = v)
    (hwt₀ : ∀ s, ((G.family E).label ⟨(G.point E s, s), G.point_mem E s⟩).1.1.2.2.2 = 0)
    (hwt₁ : ∀ s, (G.endMark E s).2.2 = 0)
    (hdesc : ∀ t : ExtSimplex L.unop.len,
      ∃ Y, deriv (fun X ↦ (G.ends E).startProfile (X, t.1)) Y < 0)
    (hstart : ∀ s : ExtSimplex L.unop.len, 1 ≤ (G.ends E).startFactor s.1)
    (hJ : IsPlanePlaced
      (((G.ends E).withEndFactor f).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      (((G.ends E).withEndFactor f).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      ((((G.ends E).withEndFactor f).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀
        fun _ ↦ 1).timedHeight ax fun _ ↦ 0) (meetEndIntervals ⟨a₀, ha₀⟩ z c)) :
    dualGraph ((G.isDualEnds E).withEndFactor hf hpos) (markTwistAction k (m + 1)) hJ
        (G.source (fun _ ↦ 1) E) (G.point E) (G.point_mem_source _ E) (G.isSource_source _ E) ∈
      (birthPart π p (IsPairClass g (p : ℕ)) B IsStarMember d ⊓
          newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L :=
  IsMeetEndAt.dualGraph_one_mem_inf_newPart hp ha₀ (fun s ↦ (hG s).withEndFactor (hfactor s))
    ((G.isDualEnds E).withEndFactor hf hpos) hax c hs hBP hall hle hπ (G.point_mem E) (G.endMark E)
    (fun s ↦ (G.isSource E s).apply_vertical) (G.isSource E) hsrc hwt₀ hwt₁ hdesc hends hstart
    hJ

end DualBase

end TangleGeneral.Higher

end
