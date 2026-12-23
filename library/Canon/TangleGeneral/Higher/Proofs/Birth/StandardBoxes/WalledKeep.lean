import Canon.TangleGeneral.Higher.Proofs.Birth.DescentKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNewPart

/-!
# Graphs between walls keep the new part

Where the members of a frame at the time zero are between walls, with intervals on both sides, and
their profiles descend, the graph over these intervals is in the new part at the births as soon as
it is in the given subobject and one chart at each parameter has the data.  This is walls in which
do not move, so it compares with no other graph.

## Main results

* `TangleGeneral.Higher.isWalledIn_self`: walls in which do not move.
* `TangleGeneral.Higher.IsStraightFrame.mem_inf_newPart_of_walled`: **the part is kept.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (spanFold)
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

variable {k n i : ℕ}

/-- **Walls in which do not move**: walls at the corners which are all the given intervals. -/
theorem isWalledIn_self {l : ℕ} {T : Type} [TopologicalSpace T] {K : Fin (k + (n + 1)) → ℕ}
    {p : Fin (n + 1)} {Q : SaddlePath k n (ExtSimplex l) T} {τ : T}
    {side : ∀ a, Fin (K a + 1) → Bool} {J : ∀ a, IntSimplex (K a) l}
    (hends : ∀ a, side a 0 = false ∧ side a (Fin.last _) = true)
    (hw : ∀ t, ∃ B : WallBudget,
      IsWalled p side B (Q.member (t, τ) (fun a b ↦ (J a).a b t) fun a b ↦ (J a).b b t) ∧
        IsWalledFold side (Q.member (t, τ) (fun a b ↦ (J a).a b t) fun a b ↦ (J a).b b t)) :
    IsWalledIn p Q τ side J J where
  ends := hends
  corners t := by
    obtain ⟨B, hB, hF⟩ := hw t
    refine ⟨B, B, ⟨hB, hF⟩, ?_, ⟨hB, hF⟩, ?_, le_rfl, le_rfl⟩ <;>
      simp only [Function.update_eq_self_iff.2 rfl]
    · exact ⟨hB, hF⟩
    · exact ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩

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
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
    L.unop.len}
  {α : TwistAction k (n + 1) (Mark k n)}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ho : ∀ t, o t ∈ fibre ρ.M t}
  {hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
    (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩))}
  {side : ∀ a, Fin ((d.unop a).len + 1) → Bool}

/-- **Between walls the graph of descending profiles is in the new part at the births**, when it is
in the given subobject and at each parameter a chart has the data. -/
theorem IsStraightFrame.mem_inf_newPart_of_walled
    (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
      (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (h : IsStraightFrame R F) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n)
    (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
    (hin : IsWalledIn p (h.saddlePath hax hn hR hRc) 0 side J J)
    (hdesc : ∀ t : ExtSimplex L.unop.len, ∃ Y, deriv (fun X ↦ F.profile (X, t.1)) Y < 0)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    (hB : B.Mem (K := d) (l := L) (frameGraph h hJ α ρ o ho hU))
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hJ α ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph h hJ α ρ o ho hU) t) dom φ G) :
    frameGraph h hJ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  have hμ := fun (Y : ℝ) (t : ExtSimplex L.unop.len) ↦
    h.saddlePath_profile_zero hax hn hR hRc t Y
  have hsm : IsSmoothAlongFibres
      (fun z : ℝ × ExtSimplex L.unop.len ↦ F.profile (z.1, z.2.1)) univ :=
    IsSmoothAlongFibres.of_contDiff_param h.contDiff_profile continuous_subtype_val univ
  have hi : ∀ t : ExtSimplex L.unop.len, ∃ x₀, IsInflectedProfile
      (fun Y ↦ F.profile (Y, t.1)) x₀ := fun t ↦ (h.inflected t.1).imp fun _ h ↦ h.1
  obtain ⟨g₁, g₂, hwin, hv, t₁, t₂, hfold⟩ :=
    hin.exists_isStraightFold hax hn hμ hsm hi fun _ ↦ 0
  rw [inIntervals_zero] at hfold
  have hat : (fun z : ℝ × ExtSimplex L.unop.len ↦
      F.profileAt (StraightFrame.moveTime (fun _ ↦ 0) z.2.1) z.1 z.2.1) =
      fun z ↦ F.profile (z.1, z.2.1) := funext fun z ↦ by
    simp [StraightFrame.profileAt, StraightFrame.moveTime, acrossScale_zero, pieceClock_zero]
  have hbox : ∀ (t : ExtSimplex L.unop.len),
      ∀ Y ∈ spanFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t,
      (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 0) t.1) Y t.1, t) ∈ boxFamily J := by
    intro t Y hY
    rw [show StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) t.1 = 0 by
      simp [StraightFrame.moveTime, acrossScale_zero]]
    rw [← inIntervals_zero p J J] at hY ⊢
    have e : (fun z : ℝ × ExtSimplex L.unop.len ↦ F.profileAt 0 z.1 z.2.1) =
        fun z ↦ F.profile (z.1, z.2.1) :=
      funext fun z ↦ by simp [StraightFrame.profileAt, pieceClock_zero]
    refine h.axisPoint_mem_inIntervals hax hn hR (fun r hr ↦ ?_) (fun hl r hr ↦ ?_) (e ▸ hY)
    · rw [h.axisPoint_zero hax hn hR hRc]
      refine hin.base_mem_start hax (w := fun _ ↦ 0) ?_ hr
      have e' : axisDir k n = ax.castSucc := Fin.ext (by simp [axisDir]; omega)
      exact e' ▸ ⟨(hY 0).1.le, (hY 0).2.le⟩
    · rw [h.axisPoint_zero hax hn hR hRc]
      refine hin.base_mem_end hax ?_ hr
      rw [← hμ]
      simpa [StraightFrame.profileAt, pieceClock_zero] using hl
  have hmem := h.frameGraph_mem_birthPart_of_exists hπ hn hp hax a₀ hR hJ o ho hU hB
    (by rw [hat]; exact hfold.isStarFold) (by rw [hat]; exact hbox) hdata
  refine ⟨hmem, h.mem_newPart_of_descent hs hBP hn hp hax a₀ hR hall (μ := frameGraph h hJ α ρ o ho hU)
    rfl (fun t ↦ ?_) hmem⟩
  obtain ⟨x₀, hx₀⟩ := hi t
  obtain ⟨Y, hY, hd⟩ := (exists_descent_iff hfold hx₀ fun Z hZ ↦
    Ioo_subset_Ioo (hwin J (mem_insert _ _) t).1 (hwin J (mem_insert _ _) t).2 (hv t Z hZ)).2
      (hdesc t)
  exact ⟨Y, by simpa [StraightFrame.profileAt, StraightFrame.moveTime, acrossScale_zero,
    pieceClock_zero] using hd, hbox t Y hY⟩

end TangleGeneral.Higher
