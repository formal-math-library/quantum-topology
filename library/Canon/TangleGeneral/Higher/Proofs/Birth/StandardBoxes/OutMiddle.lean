import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutStage

/-!
# Walls out keep the new middle

The members of a graph of a straight move at its start, whose profile is a star fold with the
axis in the box, are new in the middle exactly when each profile descends somewhere on its span.
Moving the intervals out keeps the spans of the profiles, so it keeps the new middle.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.new_middle_frameGraph_iff`: the new middle of such graphs.
* `TangleGeneral.Higher.IsStraightFrame.new_middle_frameGraph_out_iff`: **walls out keep it.**
-/

open Matrix Set Filter HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStraightFold IsStarFold spanFold)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n i l : ℕ} {p : Fin (n + 1)} {kk kk' : Fin (k + (n + 1)) → ℕ} {ι : Type} [Fintype ι]
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {ax : Fin (k + n)}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}
  {α : TwistAction k (n + 1) (Mark k n)}
  (h : IsStraightFrame R F) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
  (a₀ : ι)
  (hR : ∀ (t : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
  (ho : ∀ t, o t ∈ fibre ρ.M t)
  (hU : ∀ t : ExtSimplex l, IsSourcePlane (F.plane t.1) ax
    (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩)))
include hn hp hax hR

/-- **The new middle of graphs at the start**: each profile descends on its span. -/
theorem new_middle_frameGraph_iff {J : ∀ a, IntSimplex (kk a) l}
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    (hstar : IsStarFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1))
      (spanFold (lastTwoIntervals J) fun z ↦ F.profile (z.1, z.2.1)))
    (hin : ∀ (t : ExtSimplex l), ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) t, (F.axisPoint ax 0 Y t.1, t) ∈ boxFamily J)
    (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
      (simplexMembers (frameGraph h hJ α ρ o ho hU) s)) :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (frameGraph h hJ α ρ o ho hU) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (frameGraph h hJ α ρ o ho hU) s)) ↔
    ∀ t : ExtSimplex l, ∃ Y ∈ spanFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t,
      deriv (fun x ↦ F.profile (x, t.1)) Y < 0 := by
  set τ := frameGraph h hJ α ρ o ho hU
  have hτ : ∀ t : ExtSimplex l, StraightFrame.moveTime (fun _ ↦ 0) t.1 = 0 := fun t ↦ by
    simp [StraightFrame.moveTime, acrossScale_zero]
  have hg : (fun z : ℝ × ExtSimplex l ↦
      F.profileAt (StraightFrame.moveTime (fun _ ↦ 0) z.2.1) z.1 z.2.1) =
      fun z ↦ F.profile (z.1, z.2.1) := funext fun z ↦ by
    simp [hτ, StraightFrame.profileAt, pieceClock_zero]
  have hchart := fun t ↦ h.exists_isBirthChart hn hp hax a₀ (hR t) (fun _ ↦ 0) J
  have hc : HasMemberCharts τ.toPBordSimplex p := fun t ↦ by
    obtain ⟨dom, φ, G, sh, hb, -⟩ := hchart t
    exact ⟨dom, φ, G, sh, hb⟩
  have hs : ∀ t, IsStarAt τ.toPBordSimplex t := fun t ↦
    (isStarMember_simplexMembers_iff τ τ.toPBordSimplex (inter_eq_left.2 τ.subset_box).symm
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc t).1
      (h.isStarMember_frameGraph hn hp hax a₀ (hR t) hJ o ho hU hc (hg.symm ▸ hstar)
        fun Y hY ↦ by
          rw [hτ]
          rw [hg] at hY
          exact hin t Y hY)
  rw [new_middle_iff τ hn hc hall hs]
  refine forall_congr' fun t ↦ ?_
  obtain ⟨dom, φ, G, sh, hb, hG, hdom⟩ := hchart t
  have hG' : axisRestriction (fun x ↦ G (x, (ExtSimplex.vertex (l := 0) 0).1)) p =
      fun Y ↦ F.profile (Y, t.1) := funext fun Y ↦ (hG Y).trans (congrFun hg (Y, t))
  have hset : ∀ Y, Y ∈ foldSet τ.toPBordSimplex t ↔
      Y ∈ spanFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t := fun Y ↦ by
    rw [mem_foldSet_iff hn hb, hdom]
    refine ⟨fun e ↦ ?_, fun e ↦ by rw [hτ]; exact hin t Y e⟩
    rw [← hg]
    exact h.mem_spanFold_of_axisPoint_mem hn hax a₀ (hR t) _ e
  have hd : ∀ Y ∈ foldSet τ.toPBordSimplex t,
      deriv (fun Z ↦ foldValue τ.toPBordSimplex (Z, t)) Y =
        deriv (fun x ↦ F.profile (x, t.1)) Y := fun Y hY ↦ by
    rw [(foldValue_eventuallyEq hb hY hn).deriv_eq, hG']
  exact exists_congr fun Y ↦
    ⟨fun ⟨hY, e⟩ ↦ ⟨(hset Y).1 hY, hd Y hY ▸ e⟩,
      fun ⟨hY, e⟩ ↦ ⟨(hset Y).2 hY, (hd Y ((hset Y).2 hY)).symm ▸ e⟩⟩

/-- **Walls out keep the new middle.** -/
theorem new_middle_frameGraph_out_iff {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ}
    {J : ∀ a, IntSimplex (kk a) l} {W : AxisWindow (ExtSimplex l)} {N M : ExtSimplex l → ℝ}
    (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s)
    (hM₀ : ∀ s, 0 ≤ M s) (hC : CoversBox p J W N M) (hs : IsSurrounded c J)
    {t₁ t₂ : C(ExtSimplex l, ℝ)}
    (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
    (hc : ∀ t, c (axisDir k n) t ∈ Icc (t₁ t) (t₂ t))
    (hv : ∀ (t : ExtSimplex l) Y, deriv (fun x ↦ F.profile (x, t.1)) Y = 0 →
      F.profile (Y, t.1) ∈
        Ioo ((J (Fin.last (k + n))).a 0 t) ((J (Fin.last (k + n))).b (Fin.last _) t))
    (hin : ∀ (t : ExtSimplex l), ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) t, (F.axisPoint ax 0 Y t.1, t) ∈ boxFamily J)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
      (simplexMembers (frameGraph h hJ α ρ o ho hU) s))
    (w : Fin (l + 1) → ℝ)
    (hJ' : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w))
    (hall' : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
      (simplexMembers (frameGraph h hJ' α ρ o ho hU) s)) :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (frameGraph h hJ' α ρ o ho hU) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (frameGraph h hJ' α ρ o ho hU) s)) ↔
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (frameGraph h hJ α ρ o ho hU) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (frameGraph h hJ α ρ o ho hU) s) := by
  obtain ⟨hfold, hspan⟩ := hC.isStraightFold_outIntervals hN hM hN₀ hM₀ w hs hμ hc hn
    (fun t ↦ let ⟨x₀, h₁, _⟩ := h.inflected t.1; ⟨x₀, h₁⟩) hv
  rw [h.new_middle_frameGraph_iff hn hp hax a₀ hR o ho hU hJ' hfold.isStarFold
      (fun t Y hY ↦ mem_boxFamily_outIntervals hN hM hN₀ hM₀ w hC hs (hin t Y (hspan t ▸ hY)))
      hall',
    h.new_middle_frameGraph_iff hn hp hax a₀ hR o ho hU hJ hμ.isStarFold hin hall]
  simp only [hspan]

end TangleGeneral.Higher.IsStraightFrame
