import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValueData
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValuesKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightReach

/-!
# Moving the marks on graphs at the top axis

At the top axis the form on the plane of a birth is negative off the axis, so with the cube it is
the height at a birth.  Where the values moved at the source points of graphs have data in the
class at this height with all second derivatives along the axis, the graphs stay in the part at
the births and its new middle.

## Main definitions

* `TangleGeneral.Higher.halfForm H T`: half a form read through coordinates.

## Main results

* `TangleGeneral.Higher.IsTopFields.isAxisFunction_cubeFormHeight`: **the height at a birth.**
* `TangleGeneral.Higher.IsTopFields.exists_hasMemberAxisData_sharedGraph`: **the data of the
  graphs, at any share.**
* `TangleGeneral.Higher.GraphChoice.valuedGraph_eq_topFrameGraph`: graphs with changed values are
  the graphs of the frames.
* `TangleGeneral.Higher.GraphChoice.valuedGraph_mem_birthPart_inf_newPart`: **the part and its new
  middle are kept.**
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open CobordismGeneral (axisRestriction IsAxisFunction single_eq_smul)
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section HalfForm

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Half a form**, read through coordinates. -/
def halfForm (H : Matrix (Fin d) (Fin d) ℝ) (T : E →L[ℝ] (Fin d → ℝ)) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ a, ∑ b, (H a b / 2) •
    (((ContinuousLinearMap.proj a : (Fin d → ℝ) →L[ℝ] ℝ).comp T).smulRight
      ((ContinuousLinearMap.proj b : (Fin d → ℝ) →L[ℝ] ℝ).comp T))

/-- Its values. -/
theorem halfForm_apply (H : Matrix (Fin d) (Fin d) ℝ) (T : E →L[ℝ] (Fin d → ℝ)) (x y : E) :
    halfForm H T x y = (T x ⬝ᵥ H *ᵥ T y) / 2 := by
  simp [halfForm, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Both orders give the form, when it is symmetric. -/
theorem halfForm_add_flip {H : Matrix (Fin d) (Fin d) ℝ} (hH : Hᵀ = H)
    (T : E →L[ℝ] (Fin d → ℝ)) (x y : E) :
    halfForm H T x y + halfForm H T y x = T x ⬝ᵥ H *ᵥ T y := by
  rw [halfForm_apply, halfForm_apply,
    show T y ⬝ᵥ H *ᵥ T x = T x ⬝ᵥ H *ᵥ T y by
      rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]]
  ring

end HalfForm

namespace IsTopFields

variable {k n l : ℕ} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ} {F : TopFields k (n + 1) n l}
  (h : IsTopFields R₀ F)
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
include h

/-- The form on the planes through velocities over them is negative off the axis. -/
theorem halfForm_neg (s : ExtSimplex l) {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hT : Injective T) (hplane : ∀ x, F.plane s.1 (T x) = T x) {r : ℝ}
    (hr : T (Pi.single (Fin.last (n + 1)) 1) = r • F.axis s.1) {x : Coord (n + 2)} (hx : x ≠ 0)
    (hxp : x (Fin.last (n + 1)) = 0) : halfForm (F.hessian s.1) T x x < 0 := by
  obtain ⟨z, hz⟩ := h.exists_framing_eq s (hplane x)
  rw [halfForm_apply, ← hz]
  refine div_neg_of_neg_of_pos (h.neg s.1 z fun t ht ↦ hx ?_) two_pos
  have hr0 : r ≠ 0 := fun e ↦ by
    have := hT (hr.trans (by rw [e, zero_smul, map_zero]))
    simpa using congrFun this (Fin.last (n + 1))
  have e : x = (t / r) • Pi.single (Fin.last (n + 1)) 1 := hT <| by
    rw [map_smul, hr, smul_smul, div_mul_cancel₀ _ hr0, ← hz, ht]
  have h0 : t / r = 0 := by simpa [hxp] using (congrFun e (Fin.last (n + 1))).symm
  rw [e, h0, zero_smul]

/-- The form on the planes kills the axis. -/
theorem halfForm_axis (s : ExtSimplex l) {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hplane : ∀ x, F.plane s.1 (T x) = T x) {r : ℝ}
    (hr : T (Pi.single (Fin.last (n + 1)) 1) = r • F.axis s.1) (x : Coord (n + 2)) :
    halfForm (F.hessian s.1) T x (Pi.single (Fin.last (n + 1)) 1) = 0 ∧
      halfForm (F.hessian s.1) T (Pi.single (Fin.last (n + 1)) 1) x = 0 := by
  obtain ⟨z, hz⟩ := h.exists_framing_eq s (hplane x)
  have h₁ : halfForm (F.hessian s.1) T x (Pi.single (Fin.last (n + 1)) 1) = 0 := by
    rw [halfForm_apply, hr, ← hz, mulVec_smul, dotProduct_smul, h.kernel, smul_zero, zero_div]
  refine ⟨h₁, ?_⟩
  have e := halfForm_add_flip (h.symm s.1) T x (Pi.single (Fin.last (n + 1)) 1)
  rw [h₁, zero_add] at e
  rw [e, hr, ← hz, mulVec_smul, dotProduct_smul, h.kernel, smul_zero]

/-- **The cube with the form on the planes is a function at a birth.** -/
theorem isAxisFunction_cubeFormHeight (s : ExtSimplex l)
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hT : Injective T)
    (hplane : ∀ x, F.plane s.1 (T x) = T x) {r : ℝ}
    (hr : T (Pi.single (Fin.last (n + 1)) 1) = r • F.axis s.1) {b : ℝ} (hb : 0 < b) :
    IsAxisFunction (cubeFormHeight (Fin.last (n + 1)) (b • halfForm (F.hessian s.1) T))
      (Fin.last (n + 1)) := by
  refine CobordismGeneral.Sites.isAxisFunction_axisBilin (contDiff_id.pow 3) (fun X ↦ ?_)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x hx hxz ↦ ?_) fun x hx hxz ↦ ?_
  · show 0 < iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) X
    rw [iteratedDeriv_three_cube]
    norm_num
  · simp [(h.halfForm_axis (T := T) s hplane hr x).2]
  · simp [(h.halfForm_axis (T := T) s hplane hr x).1]
  · simpa using mul_neg_of_pos_of_neg hb (h.halfForm_neg s hT hplane hr hx (hxz _ le_rfl))
  · exact absurd (funext fun i ↦ hxz i (Fin.le_last i)) hx

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {kk kk' : Fin (k + (n + 2)) → ℕ} {J : ∀ a, IntSimplex (kk a) l} {ax : Fin (k + (n + 1))}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 2) (pathStart (markProj π (Mark k (n + 1))))
    kk' l}

/-- **The data of a graph at the time zero with values at a share**, from those of the value at the
source point along the slopes. -/
theorem exists_hasMemberAxisData_sharedGraph {a₀ : ι}
    (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
      (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hax : (ax : ℕ) + 1 = k + (n + 1)) {s : ExtSimplex l}
    (hJ : IsPlanePlaced F.centre F.plane ((F.frame R₀).timedHeight ax fun _ ↦ 0) J)
    (share : C(ExtSimplex l, unitInterval))
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax a *ᵥ x) = v)
    {T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hinj : Injective T)
    (hplane : ∀ x, F.plane s.1 (T x) = T x) (hTp : ∀ x, T x ax = x (Fin.last (n + 1)))
    (hTe : ∃ r : ℝ, T (Pi.single (Fin.last (n + 1)) 1) = r • F.axis s.1)
    {V : ℝ → Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
    (hV : ∀ c x, V c x = slopeLift ax c *ᵥ T x)
    {A : Coord (n + 2) →L[ℝ] Coord (n + 2) →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m)
    (hA : ∀ x y, m * (A x y + A y x) = T x ⬝ᵥ F.hessian s.1 *ᵥ T y)
    (hbd : ∀ b c, HasAxisValueAt (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) (ρ.label ⟨(o s, s), ho s⟩).1.1.2
        (V (a + (share s : ℝ) * (b - a))) (cubeFormHeight (Fin.last (n + 1)) A) 0 c) :
    ∃ dom φ G sh, IsBirthChart (l := 0) (Fin.last (n + 1))
        (memberOverPoint (planeGraphLabelled h.isStraightFrame_frame.isPlaneField
          h.isStraightFrame_frame.contDiff_centre
          (h.isStraightFrame_frame.contDiff_timedHeight ax fun _ ↦ 0) hJ (markTwistAction k (n + 1))
          share ρ (sectionPoints _ o ho) fun q ↦ hU q.1.2).M s) dom φ G sh ∧
      HasMemberAxisData (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))
        (simplexMembers (planeGraphLabelled h.isStraightFrame_frame.isPlaneField
          h.isStraightFrame_frame.contDiff_centre
          (h.isStraightFrame_frame.contDiff_timedHeight ax fun _ ↦ 0) hJ (markTwistAction k (n + 1))
          share ρ (sectionPoints _ o ho) fun q ↦ hU q.1.2) s) dom φ G := by
  have hτ : StraightFrame.moveTime (fun _ : Fin (l + 1) ↦ (0 : ℝ)) s.1 = 0 := by
    simp [StraightFrame.moveTime, acrossScale_zero]
  have hform : (F.frame R₀).formAt 0 s.1 = (F.frame R₀).form s.1 := by
    simp [StraightFrame.formAt, pieceClock_zero, (straightPath_zero _ _ _ _ _ _).2]
  refine h.isStraightFrame_frame.exists_hasMemberAxisData_sharedGraph_of_reference
    (p := Fin.last (n + 1)) (by simp) n.succ_pos hax a₀ (h.readSlopes_lift hR₀ s) hJ share o ho hU
    hsrc hinj hplane hTp ?_ hV (A := A) hm (fun x y ↦ ?_) fun Y hY c hc ↦ ?_
  · obtain ⟨r, hr⟩ := hTe
    refine ⟨r, ?_⟩
    rw [hr, hτ, pieceClock_zero]
    simp only [straightPathAxis, sub_zero, one_smul, zero_smul, add_zero, TopFields.frame]
    exact congrArg (r • ·) (orthoLift_orthoRead (h.posDef s.1) _).symm
  · obtain ⟨z, hz⟩ := h.exists_framing_eq s (hplane x)
    obtain ⟨z', hz'⟩ := h.exists_framing_eq s (hplane y)
    rw [hA, hτ, hform, ← hz, ← hz', dotProduct_frame_form]
    simp only [TopFields.frame]
    rw [h.rowProjection_orthoRead, sub_self, dotProduct_zero, mul_zero, zero_add,
      h.readRows_mulVec_orthoRead, h.readRows_mulVec_orthoRead, mulVec_mulVec z (F.rows s.1),
      mulVec_mulVec z' (F.rows s.1), h.rows_framing, one_mulVec, one_mulVec, dotProduct_planeForm]
  · exact hbd _ _

end IsTopFields

section Graph

variable {k n : ℕ} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 2))} {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))} {L : SimplexCategoryᵒᵖ} {F : TopFields k (n + 1) n L.unop.len}

/-- Changing the values keeps source planes over planes with the same vectors. -/
theorem GraphChoice.isSource_changeValues (G : GraphChoice S ax) (D : S.Data L)
    (f : C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)))
    {P : (Fin (L.unop.len + 1) → ℝ) →
      (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y, G.plane (fun _ ↦ 1) D s.1 y = y ↔ P s.1 y = y)
    (s : ExtSimplex L.unop.len) : IsSourcePlane (P s.1) ax
      (pathStart (markProj π (Mark k (n + 1))) ((changeValues f (G.source (fun _ ↦ 1) D)).label
        ⟨(G.point D s, s), G.point_mem _ D s⟩)) where
  apply_vertical := (G.isSource (fun _ ↦ 1) D s).apply_vertical
  axis_ne := (G.isSource (fun _ ↦ 1) D s).axis_ne
  axis_mem := (G.isSource (fun _ ↦ 1) D s).axis_mem.imp fun u hu ↦
    ⟨(hplanes s u).1 hu.1, hu.2⟩
  over t ht hr := (hplanes s _).1 ((G.isSource (fun _ ↦ 1) D s).over t ht hr)

/-- **Graphs with changed values over the planes and heights of fields are the graphs of their
frames at the time zero.** -/
theorem GraphChoice.valuedGraph_eq_topFrameGraph (G : GraphChoice S ax)
    (f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
      C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)))
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (haction : G.action = markTwistAction k (n + 1))
    (hshare : G.share (fun _ ↦ 1) D = 0) (hF : IsTopFields R₀ F)
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = F.centre s.1)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ F.plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z, y - F.centre s.1 = F.framing s.1 *ᵥ z →
      G.height (fun _ ↦ 1) D (y, s.1) = F.profile (y ax, s.1) + 1 / 2 *
        ((F.framing s.1 *ᵥ z) ⬝ᵥ F.hessian s.1 *ᵥ (F.framing s.1 *ᵥ z)))
    (hJ : IsPlanePlaced F.centre F.plane ((F.frame R₀).timedHeight ax fun _ ↦ 0)
      (G.intervals (fun _ ↦ 1) D)) :
    G.valuedGraph f w D = frameGraph hF.isStraightFrame_frame hJ (markTwistAction k (n + 1))
      (changeValues (f w D) (G.source (fun _ ↦ 1) D)) (G.point D) (G.point_mem _ D)
      (G.isSource_changeValues D (f w D) hplanes) := by
  refine Eq.trans (planeGraphLabelled_congr
    (ρ := changeValues (f w D) (G.source (fun _ ↦ 1) D)) (hP := G.isPlaneField (fun _ ↦ 1) D)
    (hc := G.contDiff_centre _ D) (hh := G.contDiff_height _ D) (hJ := G.placed _ D)
    (ho := G.point_mem _ D) (hU := fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2)
    (hP' := hF.isStraightFrame_frame.isPlaneField)
    (hc' := hF.isStraightFrame_frame.contDiff_centre)
    (hh' := hF.isStraightFrame_frame.contDiff_timedHeight ax fun _ ↦ 0) (hJ' := hJ)
    (ρ' := changeValues (f w D) (G.source (fun _ ↦ 1) D))
    (ho' := G.point_mem _ D) (hU' := fun q ↦ G.isSource_changeValues D (f w D) hplanes q.1.2)
    (PBordSimplex.ext rfl ?_) rfl rfl hshare) ?_
  · refine planeGraphSet_congr hcentre hplanes fun y s hy ↦ ?_
    obtain ⟨z, hz⟩ := hF.exists_framing_eq s hy
    exact (hheight y s z hz.symm).trans (hF.timedHeight_frame_zero ax s hz.symm).symm
  · rw [haction]
    rfl

end Graph

section Keep

variable {k n : ℕ} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 2))} {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))} {B : Sub (markedTangles π (Mark k (n + 1)))}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
  {L : SimplexCategoryᵒᵖ} {F : TopFields k (n + 1) n L.unop.len}
  {V : ExtSimplex L.unop.len → Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
  {A : ExtSimplex L.unop.len → Coord (n + 2) →L[ℝ] Coord (n + 2) →L[ℝ] ℝ}
  {m : ExtSimplex L.unop.len → ℝ}
  {slope : ExtSimplex L.unop.len → ℝ}
include hstep

/-- **Values moved along paths in the class keep the part at the births and its new middle**, on
graphs chosen with the planes and the heights on them of fields at the top axis. -/
theorem GraphChoice.valuedGraph_mem_birthPart_inf_newPart (G : GraphChoice S ax)
    (f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
      C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)))
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (haction : G.action = markTwistAction k (n + 1))
    (hshare : G.share (fun _ ↦ 1) D = 0)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
    (hG : (G.graph (fun _ ↦ 1) D).1 ∈ (birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d).obj L)
    (hF : IsTopFields R₀ F) {a₀ : ι}
    (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
      (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = F.centre s.1)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ F.plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z, y - F.centre s.1 = F.framing s.1 *ᵥ z →
      G.height (fun _ ↦ 1) D (y, s.1) = F.profile (y ax, s.1) + 1 / 2 *
        ((F.framing s.1 *ᵥ z) ⬝ᵥ F.hessian s.1 *ᵥ (F.framing s.1 *ᵥ z)))
    (hJ : IsPlanePlaced F.centre F.plane ((F.frame R₀).timedHeight ax fun _ ↦ 0)
      (G.intervals (fun _ ↦ 1) D))
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax (slope s) *ᵥ x) = v)
    (hinj : ∀ s, Injective (V s))
    (hV : ∀ s x, V s x = slopeLift ax (slope s) *ᵥ horizontal k (n + 1) (V s x))
    (hplane : ∀ s x, F.plane s.1 (horizontal k (n + 1) (V s x)) = horizontal k (n + 1) (V s x))
    (hVp : ∀ s x, horizontal k (n + 1) (V s x) ax = x (Fin.last (n + 1)))
    (hVe : ∀ s, ∃ r : ℝ,
      horizontal k (n + 1) (V s (Pi.single (Fin.last (n + 1)) 1)) = r • F.axis s.1)
    (hm : ∀ s, 0 < m s)
    (hA : ∀ s x y, m s * (A s x y + A s y x) = horizontal k (n + 1) (V s x) ⬝ᵥ
      F.hessian s.1 *ᵥ horizontal k (n + 1) (V s y))
    (hbd : ∀ s c, HasAxisValueAt (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) (f w D (s,
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩).1.1.2)) (V s)
        (cubeFormHeight (Fin.last (n + 1)) (A s)) 0 c) :
    G.valuedGraph f w D ∈ (birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d).obj L := by
  have hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane (F.plane s.1) ax
      (pathStart (markProj π (Mark k (n + 1))) ((changeValues (f w D)
        (G.source (fun _ ↦ 1) D)).label ⟨(G.point D s, s), G.point_mem _ D s⟩)) :=
    G.isSource_changeValues D (f w D) hplanes
  have e := G.valuedGraph_eq_topFrameGraph f w D haction hshare hF hcentre hplanes hheight hJ
  have hform : ∀ s, ∃ dom φ F' sh, IsBirthChart (l := 0) (Fin.last (n + 1))
      (memberOverPoint (G.valuedGraph f w D).toPBordSimplex.M s) dom φ F' sh ∧
      HasMemberAxisData (Fin.last (n + 1)) (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))
        (simplexMembers (G.valuedGraph f w D) s) dom φ F' := fun s ↦ by
    rw [e]
    refine hF.exists_hasMemberAxisData_sharedGraph
      (ρ := changeValues (f w D) (G.source (fun _ ↦ 1) D)) hR₀ hax hJ 0 (G.point D)
      (G.point_mem _ D) hU (hsrc s) (T := (horizontal k (n + 1)).comp (V s))
      (fun x y e' ↦ hinj s ((hV s x).trans
        ((congrArg (slopeLift ax (slope s) *ᵥ ·) e').trans (hV s y).symm)))
      (hplane s) (hVp s) (hVe s)
      (V := fun c ↦ (LinearMap.toContinuousLinearMap (slopeLift ax c).mulVecLin).comp
        ((horizontal k (n + 1)).comp (V s)))
      (fun _ _ ↦ rfl) (hm s) (hA s) fun b c ↦ ?_
    have e' : (LinearMap.toContinuousLinearMap (slopeLift ax (slope s)).mulVecLin).comp
        ((horizontal k (n + 1)).comp (V s)) = V s :=
      ContinuousLinearMap.ext fun x ↦ (hV s x).symm
    simp only [ContinuousMap.zero_apply, Set.Icc.coe_zero, zero_mul, add_zero]
    rw [e']
    exact hbd s c
  exact mem_birthPart_inf_newPart_of_toPBordSimplex_eq hstep hπ (Nat.succ_pos n) hBP hall
    (ρ₁ := (G.graph (fun _ ↦ 1) D).1) rfl hG hform
    (hB (K := d) (l := L) _ fun s ↦ by
      obtain ⟨dom, φ, F', sh, hch, hd⟩ := hform s
      exact hasBirthFormNear_of_memberChart hπ hch hd)

end Keep

end TangleGeneral.Higher

end
