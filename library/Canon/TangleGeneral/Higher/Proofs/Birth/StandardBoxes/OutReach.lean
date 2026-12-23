import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightReach

/-!
# Walls out stay in the new middle of the part

The graphs of straight members at the start keep the new middle while the walls move out, so
inside the part at the births they keep the new part.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_newPart_frameGraph_out`: **walls out keep the new
  part.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {α : TwistAction k (n + 1) (Mark k n)}
  {kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
    L.unop.len}

include hBP in
/-- **Walls out keep the new part** of the part at the births. -/
theorem IsStraightFrame.mem_newPart_frameGraph_out (hF : IsStraightFrame R F) (hn : 0 < n)
    (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ t, o t ∈ fibre ρ.M t)
    (hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩)))
    {c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ}
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {W : AxisWindow (ExtSimplex L.unop.len)}
    {N M : ExtSimplex L.unop.len → ℝ} (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M)
    (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s) (hC : CoversBox p J W N M) (hs : IsSurrounded c J)
    {t₁ t₂ : C(ExtSimplex L.unop.len, ℝ)}
    (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
    (hc : ∀ t, c (axisDir k n) t ∈ Icc (t₁ t) (t₂ t))
    (hv : ∀ (t : ExtSimplex L.unop.len) Y, deriv (fun x ↦ F.profile (x, t.1)) Y = 0 →
      F.profile (Y, t.1) ∈
        Ioo ((J (Fin.last (k + n))).a 0 t) ((J (Fin.last (k + n))).b (Fin.last _) t))
    (hin : ∀ (t : ExtSimplex L.unop.len), ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) t, (F.axisPoint ax 0 Y t.1, t) ∈ boxFamily J)
    {hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J}
    (w : Fin (L.unop.len + 1) → ℝ)
    {hJ' : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w)}
    (hmem₀ : frameGraph hF hJ α ρ o ho hU ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hnew : frameGraph hF hJ α ρ o ho hU ∈ (newPart h.mem_of_simplicial d).obj L)
    (hmem : frameGraph hF hJ' α ρ o ho hU ∈ (birthPart π p Q B IsStarMember d).obj L) :
    frameGraph hF hJ' α ρ o ho hU ∈ (newPart h.mem_of_simplicial d).obj L :=
  (mem_newPart_iff_new_middle h hBP hmem).2
    ((hF.new_middle_frameGraph_out_iff hn hp hax a₀ hR o ho hU hN hM hN₀ hM₀ hC hs hμ hc hv hin
      hJ (hall _ hmem₀.1.2) w hJ' (hall _ hmem.1.2)).2
      ((mem_newPart_iff_new_middle h hBP hmem₀).1 hnew))

end TangleGeneral.Higher
