import Canon.TangleGeneral.Higher.Proofs.Birth.NewMiddleKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WalledIn

/-!
# Walls in keep the new part

The time one of a straight move is the time zero of the frame of its end.  Where the members of a
frame at the time zero are between walls at the corners of walls in, with intervals on both sides,
the graphs over the intervals on the way in are in the new part at the births as soon as those over
the far intervals are, when they are in the given subobject and some of their charts have the data.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.endFrame`: **the frame of the end.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.endFrame`: it is a frame of straight moves.
* `TangleGeneral.Higher.StraightFrame.timedHeight_endFrame`: its heights at the time zero.
* `TangleGeneral.Higher.IsStraightFrame.frameGraph_endFrame`: **its graphs.**
* `TangleGeneral.Higher.IsStraightFrame.mem_inf_newPart_wallsIn`: **walls in stay in the new
  part.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open Canon.Bordism (IsSmoothAlongFibres)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The frame of the end of a straight move: the axis along the dual vector of the last row, the
weighted model as form and the profile at the end. -/
def StraightFrame.endFrame (F : StraightFrame k n i l) : StraightFrame k n i l where
  centre := F.centre
  plane := F.plane
  read := F.read
  lift := F.lift
  rows := F.rows
  axis u := dualRow (F.rows u) (Fin.last i)
  form u := F.weight u • birthModelForm (F.scale u) (F.rows u) (dualRow (F.rows u) (Fin.last i))
  profile := F.model
  model := F.model
  scale := F.scale
  weight := F.weight

/-- **At the time zero its heights are those at the time one.** -/
theorem StraightFrame.timedHeight_endFrame (F : StraightFrame k n i l) (ax : Fin (k + n))
    (y : Fin (k + n) → ℝ) (s : ExtSimplex l) :
    F.endFrame.timedHeight ax (fun _ ↦ 0) (y, s.1) =
      F.timedHeight ax (fun _ ↦ 1) (y, s.1) := by
  rw [StraightFrame.timedHeight_zero, StraightFrame.timedHeight_one]
  rfl

namespace IsStraightFrame

/-- **The frame of the end is one of straight moves.** -/
theorem endFrame {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) :
    IsStraightFrame R F.endFrame where
  contDiff_centre := h.contDiff_centre
  isPlaneField := h.isPlaneField
  contDiff_read := h.contDiff_read
  read_lift := h.read_lift
  lift_read := h.lift_read
  contDiff_rows := h.contDiff_rows
  contDiff_axis a := contDiff_iff_contDiffAt.2 fun u ↦
    contDiffAt_dualRow (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (h.isUnit_det u) (Fin.last i) a
  contDiff_form a b := contDiff_iff_contDiffAt.2 fun u ↦ by
    simpa [StraightFrame.endFrame, (straightPath_one _ _ _ _ _).2] using
      contDiffAt_straightPathForm h.contDiff_scale.contDiffAt h.contDiff_weight.contDiffAt
        (contDiffAt_const (c := (1 : ℝ))) (contDiffAt_const (c := (1 : ℝ)))
        (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (fun a ↦ (h.contDiff_axis a).contDiffAt)
        (fun a b ↦ (h.contDiff_form a b).contDiffAt) (h.isUnit_det u) (h.axis_span u)
        (h.axis_dual u) (right_mem_Icc.2 zero_le_one) a b
  contDiff_profile := h.contDiff_model
  contDiff_model := h.contDiff_model
  contDiff_scale := h.contDiff_scale
  contDiff_weight := h.contDiff_weight
  span_mem := h.span_mem
  isUnit_det := h.isUnit_det
  axis_span u := rowProjection_mulVec_dualRow (h.isUnit_det u) _
  axis_dual u := dualRow_self_pos (h.isUnit_det u) _
  axis_rise u a := by
    have e := ((h.straightPath_mem 1 u).1 a).2.1
    rwa [pieceClock_one (by norm_num), (straightPath_one 0 0 _ _ 0).1] at e
  isAligned u := by
    simpa [StraightFrame.endFrame, StraightFrame.formAt,
      pieceClock_one (show (0 : ℕ) ≤ 2 by norm_num), pieceClock_one (show 1 ≤ 2 by norm_num),
      (straightPath_one _ _ _ _ _).2, (straightPath_one 0 0 _ _ 0).1] using
        (h.straightPath_mem 1 u).2.1
  isSlopeForm u a := by
    simpa [StraightFrame.endFrame, StraightFrame.formAt,
      pieceClock_one (show (0 : ℕ) ≤ 2 by norm_num), pieceClock_one (show 1 ≤ 2 by norm_num),
      (straightPath_one _ _ _ _ _).2] using (h.straightPath_mem 1 u).2.2 a
  scale_pos := h.scale_pos
  scale_le := h.scale_le
  weight_pos := h.weight_pos
  inflected u :=
    let ⟨x₀, _, h₂, _⟩ := h.inflected u
    ⟨x₀, h₂, h₂, Iff.rfl⟩

section Path

variable {ι : Type*} [Fintype ι] {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (t : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  (hRc : ∀ a b, Continuous fun t : ExtSimplex l ↦ R t.1 a₀ a b) (t : ExtSimplex l)

/-- The axis of the member at the time zero. -/
theorem axisPoint_zero (Y : ℝ) (r : Fin (k + n)) :
    F.axisPoint ax 0 Y t.1 r.castSucc = (h.saddlePath hax hn hR hRc).centre (t, 0) r +
      Y * (h.saddlePath hax hn hR hRc).speed (t, 0) r := by
  simp only [IsStraightFrame.saddlePath, ContinuousMap.coe_mk, StraightFrame.unitSpeed,
    StraightFrame.axisPoint, Fin.snoc_castSucc, Icc.coe_zero, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Its profile. -/
theorem saddlePath_profile_zero (Y : ℝ) :
    F.profile (Y, t.1) = (h.saddlePath hax hn hR hRc).profile (Y, (t, 0)) := by
  simp [IsStraightFrame.saddlePath, StraightFrame.profileAt, pieceClock_zero]

/-- The member of the frame of the end at the time zero is that of the move at the time one. -/
theorem saddlePath_endFrame {K : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ a, Fin (K a + 1) → ℝ) :
    (h.endFrame.saddlePath hax hn hR hRc).member (t, 0) lo hi =
      (h.saddlePath hax hn hR hRc).member (t, 1) lo hi := by
  simp [SaddlePath.member, IsStraightFrame.saddlePath, StraightFrame.unitSpeed,
    StraightFrame.profileAt, StraightFrame.rawForm, StraightFrame.formAt,
    StraightFrame.acrossMap, StraightFrame.endFrame, pieceClock_zero,
    pieceClock_one (show (0 : ℕ) ≤ 2 by norm_num), pieceClock_one (show 1 ≤ 2 by norm_num),
    pieceClock_one (le_refl 2), straightPathAxis, straightPathForm]

end Path

end IsStraightFrame

/-- Ends of windows on the way in are between those of both ends. -/
theorem inIntervals_window {K : Fin (k + (n + 1)) → ℕ} {J₀ J₁ : ∀ a, IntSimplex (K a) l}
    {g₁ g₂ : ExtSimplex l → ℝ}
    (hwin : ∀ J ∈ ({J₀, J₁} : Set _), ∀ s, (J (Fin.last (k + n))).a 0 s ≤ g₁ s ∧
      g₂ s ≤ (J (Fin.last (k + n))).b (Fin.last _) s)
    (p : Fin (n + 1)) (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    (inIntervals p J₀ J₁ w (Fin.last (k + n))).a 0 s ≤ g₁ s ∧
      g₂ s ≤ (inIntervals p J₀ J₁ w (Fin.last (k + n))).b (Fin.last _) s := by
  obtain ⟨θ, hθ, e⟩ :=
    inIntervals_apply (p := p) (J₀ := J₀) (J₁ := J₁) (w := w) (Fin.last (k + n)) s
  obtain ⟨h₀, h₀'⟩ := hwin J₀ (mem_insert _ _) s
  obtain ⟨h₁, h₁'⟩ := hwin J₁ (mem_insert_of_mem _ rfl) s
  rw [(e 0).1, (e _).2]
  exact ⟨convex_Iic (g₁ s) (mem_Iic.2 h₀) (mem_Iic.2 h₁) (sub_nonneg.2 hθ.2) hθ.1
      (sub_add_cancel 1 _),
    convex_Ici (g₂ s) (mem_Ici.2 h₀') (mem_Ici.2 h₁') (sub_nonneg.2 hθ.2) hθ.1
      (sub_add_cancel 1 _)⟩

variable {p : Fin (n + 1)} {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  {L : SimplexCategoryᵒᵖ} {R : (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {ax : Fin (k + n)} {a₀ : ι}
  {J₀ J₁ : ∀ a, IntSimplex (d.unop a).len L.unop.len} {kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
    L.unop.len}
  {α : TwistAction k (n + 1) (Mark k n)}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ho : ∀ t, o t ∈ fibre ρ.M t}
  {hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
    (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩))}
  {side : ∀ a, Fin ((d.unop a).len + 1) → Bool} {w : Fin (L.unop.len + 1) → ℝ}

/-- **The graph of the frame of the end at the time zero is that of the move at the time one.** -/
theorem IsStraightFrame.frameGraph_endFrame (h : IsStraightFrame R F)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 1) J₀)
    (hJ' : IsPlanePlaced F.endFrame.centre F.endFrame.plane
      (F.endFrame.timedHeight ax fun _ ↦ 0) J₀) :
    frameGraph h.endFrame hJ' α ρ o ho hU = frameGraph h hJ α ρ o ho hU :=
  planeGraphLabelled_congr (hU := fun q ↦ hU q.1.2) (hU' := fun q ↦ hU q.1.2)
    (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun y t ↦ F.timedHeight_endFrame ax y t) rfl) rfl rfl rfl

/-- **Walls in stay in the new part at the births**, between walls at the corners with intervals on
both sides, when the far graph is in it, the graphs are in the given subobject and their charts
have the data. -/
theorem IsStraightFrame.mem_inf_newPart_wallsIn
    (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
      (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (h : IsStraightFrame R F) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n)
    (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
    (hin : IsWalledIn p (h.saddlePath hax hn hR hRc) 0 side J₀ J₁)
    (hJ₀ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J₀)
    (hmem₀ : frameGraph h hJ₀ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
    (hplaced : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
      (inIntervals p J₀ J₁ w))
    (hB : B.Mem (K := d) (l := L) (frameGraph h hplaced α ρ o ho hU))
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hplaced α ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph h hplaced α ρ o ho hU) t) dom φ G) :
    frameGraph h hplaced α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  have hμ := fun (Y : ℝ) (t : ExtSimplex L.unop.len) ↦
    h.saddlePath_profile_zero hax hn hR hRc t Y
  have hsm : IsSmoothAlongFibres
      (fun z : ℝ × ExtSimplex L.unop.len ↦ F.profile (z.1, z.2.1)) univ :=
    IsSmoothAlongFibres.of_contDiff_param h.contDiff_profile continuous_subtype_val univ
  have hi : ∀ t : ExtSimplex L.unop.len, ∃ x₀, IsInflectedProfile
      (fun Y ↦ F.profile (Y, t.1)) x₀ := fun t ↦ (h.inflected t.1).imp fun _ h ↦ h.1
  obtain ⟨g₁, g₂, hwin, hv, t₁, t₂, hfold⟩ := hin.exists_isStraightFold hax hn hμ hsm hi w
  obtain ⟨g₁', g₂', hwin', hv', t₁', t₂', hfold'⟩ :=
    hin.exists_isStraightFold hax hn hμ hsm hi fun _ ↦ 0
  have hbase₀ : ∀ (w : Fin (L.unop.len + 1) → ℝ) (t : ExtSimplex L.unop.len),
      ∀ Y ∈ spanFold (lastTwoIntervals (inIntervals p J₀ J₁ w))
        (fun z ↦ F.profile (z.1, z.2.1)) t,
      ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n → F.axisPoint ax 0 Y t.1 r.castSucc ∈
        Ioo ((J₀ r.castSucc).a 0 t) ((J₀ r.castSucc).b (Fin.last _) t) :=
    fun w t Y hY r hr ↦ by
      rw [h.axisPoint_zero hax hn hR hRc]
      refine hin.base_mem_start hax (w := w) ?_ hr
      have e : axisDir k n = ax.castSucc := Fin.ext (by simp [axisDir]; omega)
      exact e ▸ ⟨(hY 0).1.le, (hY 0).2.le⟩
  have hbase₁ : ∀ (t : ExtSimplex L.unop.len) (Y : ℝ), F.profile (Y, t.1) ∈
        Ioo ((J₁ (Fin.last (k + n))).a 0 t) ((J₁ (Fin.last (k + n))).b (Fin.last _) t) →
      ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n → F.axisPoint ax 0 Y t.1 r.castSucc ∈
        Ioo ((J₁ r.castSucc).a 0 t) ((J₁ r.castSucc).b (Fin.last _) t) := fun t Y hY r hr ↦ by
    rw [h.axisPoint_zero hax hn hR hRc]
    exact hin.base_mem_end hax (hμ Y t ▸ hY) hr
  have hmem := h.frameGraph_in_mem_birthPart w hπ hn hp hax a₀ hR hplaced o ho hU hB hfold
    (hbase₀ w) hbase₁ hdata
  refine ⟨hmem, (mem_newPart_iff_new_middle hs hBP hmem).2 ?_⟩
  have h₀ := inIntervals_zero p J₀ J₁
  have hbox : ∀ (w : Fin (L.unop.len + 1) → ℝ) (t : ExtSimplex L.unop.len),
      ∀ Y ∈ spanFold (lastTwoIntervals (inIntervals p J₀ J₁ w))
        (fun z ↦ F.profile (z.1, z.2.1)) t,
      (F.axisPoint ax 0 Y t.1, t) ∈ boxFamily (inIntervals p J₀ J₁ w) :=
    fun w t Y hY ↦ by
      have e : (fun z : ℝ × ExtSimplex L.unop.len ↦ F.profileAt 0 z.1 z.2.1) =
          fun z ↦ F.profile (z.1, z.2.1) :=
        funext fun z ↦ by simp [StraightFrame.profileAt, pieceClock_zero]
      refine h.axisPoint_mem_inIntervals hax hn hR (hbase₀ w t Y hY) (fun hl ↦ hbase₁ t Y ?_)
        (e ▸ hY)
      simpa [StraightFrame.profileAt, pieceClock_zero] using hl
  have hin₀ := hbox fun _ ↦ 0
  rw [h₀] at hin₀ hfold'
  refine (h.new_middle_frameGraph_in_iff hn hp hax a₀ hR o ho hU hfold' hfold
    (fun J hJ t Y hY ↦ ?_) hin₀ (hbox w) hJ₀ hplaced (hall _ hmem₀.1.1.2) (hall _ hmem.1.2)).2
      ((mem_newPart_iff_new_middle hs hBP hmem₀.1).1 hmem₀.2)
  rcases hJ with rfl | rfl
  · exact Ioo_subset_Ioo (hwin _ (mem_insert _ _) t).1 (hwin _ (mem_insert _ _) t).2 (hv t Y hY)
  · exact Ioo_subset_Ioo (inIntervals_window hwin p w t).1 (inIntervals_window hwin p w t).2
      (hv t Y hY)

end TangleGeneral.Higher
