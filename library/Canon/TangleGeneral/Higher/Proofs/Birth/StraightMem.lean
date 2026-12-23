import Canon.TangleGeneral.Higher.Proofs.Birth.StraightReach

/-!
# Straight moves stay in the new part at the births

Let the graph of a straight frame at the time zero be in the new part at the births of a class
which holds the members with forms there, the profiles at both ends be straight folds between the
same first times with critical values in one gap, the model descend and the axis over the folds lie
in the box.  Then where the members of the graph at a time have charts with data in the condition
the graph is in the new part at the births, so frames with such data are a choice of frames in it.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.frameGraph_mem_inf_newPart`: **the straight move stays in
  the new part at the births.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {α : TwistAction k (n + 1) (Mark k n)}

include hBP in
/-- **The straight move stays in the new part at the births.** -/
theorem frameGraph_mem_inf_newPart (h : IsStraightFrame R F)
    (hle : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (u : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R u.1 a₀ *ᵥ x) a = F.lift u.1 x r)
    {w : Fin (L.unop.len + 1) → ℝ} {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J)
    (hJ₀ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    {kk' : Fin (k + (n + 1)) → ℕ}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len}
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    (hzero : frameGraph h hJ₀ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
    {t t' : C(ExtSimplex L.unop.len, ℝ)} {g₁ g₂ : ExtSimplex L.unop.len → ℝ}
    (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t t')
    (hν : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.model (z.1, z.2.1)) t t')
    (hgap : ∀ u j, (lastTwoIntervals J).hi 1 j u ≤ g₁ u ∨ g₂ u ≤ (lastTwoIntervals J).lo 1 j u)
    (hwin : ∀ u, (lastTwoIntervals J).lo 1 0 u ≤ g₁ u ∧
      g₂ u ≤ (lastTwoIntervals J).hi 1 (Fin.last _) u)
    (hv : ∀ u : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ F.profile (x, u.1)) Y = 0 →
      F.profile (Y, u.1) ∈ Ioo (g₁ u) (g₂ u))
    (hv' : ∀ u : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ F.model (x, u.1)) Y = 0 →
      F.model (Y, u.1) ∈ Ioo (g₁ u) (g₂ u))
    (hmodel : ∀ u : ExtSimplex L.unop.len, ∃ Y, deriv (fun x ↦ F.model (x, u.1)) Y < 0)
    (hin : ∀ u : ExtSimplex L.unop.len, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) u,
      (F.axisPoint ax (StraightFrame.moveTime w u.1) Y u.1, u) ∈ boxFamily J)
    (hdata : ∀ u, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hJ α ρ o ho hU).M u) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph h hJ α ρ o ho hU) u)
        dom φ G) :
    frameGraph h hJ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  have hcharts : HasMemberCharts
      (frameGraph h hJ α ρ o ho hU).toPBordSimplex p := fun u ↦ by
    obtain ⟨dom, φ, G, sh, hb, -⟩ := hdata u
    exact ⟨dom, φ, G, sh, hb⟩
  have hB : B.Mem (K := d) (l := L) (frameGraph h hJ α ρ o ho hU) :=
    hle _ fun u ↦ by
      obtain ⟨dom, φ, G, sh, hb, hd⟩ := hdata u
      exact hasBirthFormNear_of_memberChart hπ hb hd
  have hbirth : frameGraph h hJ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d).obj L :=
    mem_birthPart_of_memberCharts hπ _ hB (fun u ↦ h.isStarMember_frameGraph hn hp hax a₀ (hR u) hJ
      o ho hU hcharts (h.isStarFold_profileAt _ w hμ hν hgap hwin hv hv') (hin u)) hdata
  exact ⟨hbirth, h.mem_newPart_straightMembers hs hBP hn hp hax a₀ hR hall rfl rfl hμ hwin hv hv'
    hin hmodel hbirth hzero.1 hzero.2⟩

end TangleGeneral.Higher.IsStraightFrame

end
