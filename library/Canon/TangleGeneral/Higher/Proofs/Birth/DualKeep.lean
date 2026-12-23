import Canon.TangleGeneral.Higher.Proofs.Birth.DualProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WalledKeep

/-!
# Moves of framings keep the new part

Where the profiles of both ends of a move of framings descend, so do those of all times, at their
inflection.  So where the members at all times are between walls, with intervals on both sides,
the graphs of the move are in the new part at the births as soon as they are in the given
subobject and their charts have the data along the axes.

## Main results

* `TangleGeneral.Higher.IsDualEnds.exists_descent`: descending profiles on the way.
* `TangleGeneral.Higher.IsDualEnds.dualGraph_mem_inf_newPart`: **the part is kept.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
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

variable {k n i : ℕ} {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {a₀ : ι}

/-- **On the way the profiles descend where those of both ends do.** -/
theorem IsDualEnds.exists_descent {l : ℕ} {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D)
    (w : Fin (l + 1) → ℝ) (u : Fin (l + 1) → ℝ)
    (hs : ∃ Y, deriv (fun X ↦ D.startProfile (X, u)) Y < 0)
    (he : ∃ Y, deriv (fun X ↦ D.endProfile (X, u)) Y < 0) :
    ∃ Y, deriv (fun X ↦ (D.timedFrame R₀ a₀ w).profile (X, u)) Y < 0 := by
  obtain ⟨x₀, h₀, h₁⟩ := h.inflected u
  obtain ⟨Y₀, hY₀⟩ := hs
  obtain ⟨Y₁, hY₁⟩ := he
  have hc : DualEnds.formClock (StraightFrame.moveTime w) u ∈ Icc (0 : ℝ) 1 := pieceClock_mem _ _
  refine ⟨x₀, ?_⟩
  show deriv (fun X ↦ (1 - DualEnds.formClock (StraightFrame.moveTime w) u) * D.startProfile (X, u) +
    DualEnds.formClock (StraightFrame.moveTime w) u * D.endProfile (X, u)) x₀ < 0
  refine (congrFun (h₀.deriv_blend h₁ _) x₀).trans_lt ?_
  exact (convex_Iio (0 : ℝ)) ((h₀.deriv_le Y₀).trans_lt hY₀) ((h₁.deriv_le Y₁).trans_lt hY₁)
    (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 _)

variable {p : Fin (n + 1)} {ax : Fin (k + n)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  {L : SimplexCategoryᵒᵖ} {D : DualEnds k n i L.unop.len}
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun a ↦ (d.unop a).len) L.unop.len}
  {α : TwistAction k (n + 1) (Mark k n)}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ho : ∀ t, o t ∈ fibre ρ.M t}
  {hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (D.plane t.1) ax
    (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩))}
  {side : ∀ a, Fin ((d.unop a).len + 1) → Bool} {w : Fin (L.unop.len + 1) → ℝ}

/-- **Between walls the graphs of a move of framings are in the new part at the births**, when the
profiles of both ends descend, the graphs are in the given subobject and at each parameter a chart
has the data. -/
theorem IsDualEnds.dualGraph_mem_inf_newPart
    (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
      (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (h : IsDualEnds R₀ a₀ D) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n)
    (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hdesc : ∀ t : ExtSimplex L.unop.len, (∃ Y, deriv (fun X ↦ D.startProfile (X, t.1)) Y < 0) ∧
      ∃ Y, deriv (fun X ↦ D.endProfile (X, t.1)) Y < 0)
    (hends : ∀ a, side a 0 = false ∧ side a (Fin.last _) = true)
    (hwalls : ∀ t : ExtSimplex L.unop.len, ∃ (τ : I) (W : WallBudget),
      (τ : ℝ) = StraightFrame.moveTime w t.1 ∧
        IsWalled p side W ((h.saddlePath hax hn hR₀).member (t, τ)
          (fun a b ↦ (J a).a b t) fun a b ↦ (J a).b b t) ∧
        IsWalledFold side ((h.saddlePath hax hn hR₀).member (t, τ)
          (fun a b ↦ (J a).a b t) fun a b ↦ (J a).b b t))
    (hJ : IsPlanePlaced (D.timedFrame R₀ a₀ w).centre (D.timedFrame R₀ a₀ w).plane
      ((D.timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) J)
    (hB : B.Mem (K := d) (l := L) (dualGraph h α hJ ρ o ho hU))
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (dualGraph h α hJ ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (dualGraph h α hJ ρ o ho hU) t) dom φ G) :
    dualGraph h α hJ ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  have hτ := DualEnds.contDiff_moveTime w
  have hG := h.isDualFields_fieldsAt (StraightFrame.moveTime w) hτ
  refine IsStraightFrame.mem_inf_newPart_of_walled hs hBP hall (h.isStraightFrame_timedFrame w)
    hπ hn hp hax (a₀ := a₀) (fun t a r ha hr ↦ IsDualEnds.readSlopes_apply _ (hR₀ a r ha hr) t.1)
    (IsDualEnds.continuous_readSlopes hG) (isWalledIn_self hends fun t ↦ ?_)
    (fun t ↦ h.exists_descent w t.1 (hdesc t).1 (hdesc t).2) hJ hB hdata
  obtain ⟨τ, W, ht, hW, hF⟩ := hwalls t
  have e := h.saddlePath_member hax hn hR₀ hτ t ht (fun a b ↦ (J a).a b t) fun a b ↦ (J a).b b t
  exact ⟨W, e ▸ hW, e ▸ hF⟩

end TangleGeneral.Higher
