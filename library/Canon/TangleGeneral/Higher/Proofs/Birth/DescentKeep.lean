import Canon.TangleGeneral.Higher.Proofs.Birth.StraightReach

/-!
# Graphs of straight frames which descend in their boxes

A graph of a straight frame is in the part at the births when at each parameter its profile gives a
star and one of its charts has data along the axis, and it is then new in the middle when at each
parameter the profile descends at a point of the axis in the box.  So no comparison with the start
of a move is needed where the profiles of both its ends descend.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.frameGraph_mem_birthPart_of_exists`: **the part.**
* `TangleGeneral.Higher.IsStraightFrame.mem_newPart_of_descent`: **the new middle.**
-/

open CategoryTheory Opposite Matrix Set Filter HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStarFold spanFold)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ} {R : (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {w : Fin (L.unop.len + 1) → ℝ}
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}

/-- **A graph of a straight frame is in the part at the births** when at each parameter the profile
of the time gives a star and a chart has data in the condition. -/
theorem IsStraightFrame.frameGraph_mem_birthPart_of_exists (h : IsStraightFrame R F)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    {kk' : Fin (k + (n + 1)) → ℕ} {α : TwistAction k (n + 1) (Mark k n)}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len}
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ t, o t ∈ fibre ρ.M t)
    (hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩)))
    (hB : B.Mem (K := d) (l := L) (frameGraph h hJ α ρ o ho hU))
    (hstar : IsStarFold (lastTwoIntervals J)
      (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1)
      (spanFold (lastTwoIntervals J)
        fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1))
    (hin : ∀ (t : ExtSimplex L.unop.len), ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) t,
      (F.axisPoint ax (StraightFrame.moveTime w t.1) Y t.1, t) ∈ boxFamily J)
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hJ α ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph h hJ α ρ o ho hU) t) dom φ G) :
    frameGraph h hJ α ρ o ho hU ∈ (birthPart π p Q B IsStarMember d).obj L := by
  have hc : HasMemberCharts (frameGraph h hJ α ρ o ho hU).toPBordSimplex p := fun t ↦ by
    obtain ⟨dom, φ, G, sh, hb, -⟩ := hdata t
    exact ⟨dom, φ, G, sh, hb⟩
  exact mem_birthPart_of_memberCharts hπ (frameGraph h hJ α ρ o ho hU) hB
    (fun t ↦ h.isStarMember_frameGraph hn hp hax a₀ (hR t) hJ o ho hU hc hstar (hin t)) hdata

variable {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)

include hBP in
/-- **Such graphs in the part are new in the middle** where their profiles descend at points of the
axis in the box. -/
theorem IsStraightFrame.mem_newPart_of_descent (hF : IsStraightFrame R F) (hn : 0 < n)
    (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    {μ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len}
    (hM : μ.M = planeGraphSet F.centre F.plane (F.timedHeight ax w) J)
    (hdesc : ∀ t : ExtSimplex L.unop.len, ∃ Y,
      deriv (fun X ↦ F.profileAt (StraightFrame.moveTime w t.1) X t.1) Y < 0 ∧
        (F.axisPoint ax (StraightFrame.moveTime w t.1) Y t.1, t) ∈ boxFamily J)
    (hmem : μ ∈ (birthPart π p Q B IsStarMember d).obj L) :
    μ ∈ (newPart h.mem_of_simplicial d).obj L := by
  have hchart : ∀ t : ExtSimplex L.unop.len, ∃ dom φ G sh,
      IsBirthChart (l := 0) p (memberOverPoint μ.toPBordSimplex.M t) dom φ G sh ∧
      (∀ Y, axisRestriction (fun x ↦ G (x, (ExtSimplex.vertex (l := 0) 0).1)) p Y =
        F.profileAt (StraightFrame.moveTime w t.1) Y t.1) ∧
      ∀ Y, ((Pi.single p Y, (ExtSimplex.vertex (l := 0) 0).1) ∈ dom ↔
          (F.axisPoint ax (StraightFrame.moveTime w t.1) Y t.1, t) ∈ boxFamily J) := fun t ↦ by
    obtain ⟨dom, φ, G, sh, hb⟩ := hF.exists_isBirthChart hn hp hax a₀ (hR t) w J (s := t)
    exact ⟨dom, φ, G, sh, by rw [show μ.toPBordSimplex.M = _ from hM]; exact hb⟩
  have hc : HasMemberCharts μ.toPBordSimplex p := fun t ↦ by
    obtain ⟨dom, φ, G, sh, hb, -⟩ := hchart t
    exact ⟨dom, φ, G, sh, hb⟩
  have hs : ∀ t, IsStarAt μ.toPBordSimplex t := fun t ↦
    (isStarMember_simplexMembers_iff μ μ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ μ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc t).1 (hmem.2 t)
  refine (mem_newPart_iff_new_middle h hBP hmem).2
    ((new_middle_iff μ hn hc (hall _ hmem.1.2) hs).2 fun t ↦ ?_)
  obtain ⟨Y, hd, hY⟩ := hdesc t
  obtain ⟨dom, φ, G, sh, hb, hG, hdom⟩ := hchart t
  have hYμ : Y ∈ foldSet μ.toPBordSimplex t := (mem_foldSet_iff hn hb).2 ((hdom Y).2 hY)
  refine ⟨Y, hYμ, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (f := fun X ↦ F.profileAt (StraightFrame.moveTime w t.1) X t.1)]
  · exact hd
  · filter_upwards [((hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left t)).eventually_mem
      (show Y ∈ (fun Z ↦ (Z, t)) ⁻¹' {z | z.1 ∈ foldSet μ.toPBordSimplex z.2} from hYμ)] with Z hZ
    exact (foldValue_eq hn hb hZ).trans (hG Z)

end TangleGeneral.Higher
