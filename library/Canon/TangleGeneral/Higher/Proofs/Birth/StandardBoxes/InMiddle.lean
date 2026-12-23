import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutMiddle

/-!
# Walls in keep the new middle

An inflected profile which is a straight fold with its critical values in the window descends
somewhere on its span exactly when it descends anywhere, whatever the intervals.  So graphs of
straight members whose profiles stay straight folds while the walls move in keep the new middle.

## Main results

* `TangleGeneral.Higher.exists_descent_iff`: descending on the span.
* `TangleGeneral.Higher.IsStraightFrame.new_middle_frameGraph_in_iff`: **walls in keep it.**
-/

open Matrix Set Function HigherBord HigherTangle
open CobordismLow (MovingGrid)
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **A straight fold descends on its span where it descends at all**, when its critical values
are in the window. -/
theorem exists_descent_iff {P : Type} [TopologicalSpace P] {K : Fin 2 → ℕ} {D : MovingGrid P K}
    {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q) {s : P} {x₀ : ℝ}
    (hx₀ : IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
    (hv : ∀ X, deriv (fun x ↦ μ (x, s)) X = 0 →
      μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) :
    (∃ Y ∈ spanFold D μ s, deriv (fun x ↦ μ (x, s)) Y < 0) ↔
      ∃ Y, deriv (fun x ↦ μ (x, s)) Y < 0 := by
  refine ⟨fun ⟨Y, _, hY⟩ ↦ ⟨Y, hY⟩, fun ⟨Y, hY⟩ ↦ ⟨Y, ?_, hY⟩⟩
  have hlast := hx₀.mem_of_deriv_nonpos hv hY.le
  obtain ⟨h₁, h₂⟩ := h.left s (p s) (h.inside s).1 le_rfl
  obtain ⟨h₃, h₄⟩ := h.right s (q s) le_rfl (h.inside s).2.2
  have hp : p s < Y := lt_of_not_ge fun e ↦
    hY.not_gt ((hx₀.rising_beyond hv).1 h₁ e)
  have hq : Y < q s := lt_of_not_ge fun e ↦
    hY.not_gt ((hx₀.rising_beyond hv).2 h₃ e)
  intro r
  fin_cases r
  · exact ⟨(h.inside s).1.trans hp, hq.trans (h.inside s).2.2⟩
  · exact hlast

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

/-- **Walls in keep the new middle**: it is that of any intervals over which the profiles are
straight folds with their critical values in the window and the axis in the box. -/
theorem IsStraightFrame.new_middle_frameGraph_in_iff {J J' : ∀ a, IntSimplex (kk a) l}
    {t₁ t₂ t₁' t₂' : C(ExtSimplex l, ℝ)}
    (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
    (hμ' : IsStraightFold (lastTwoIntervals J') (fun z ↦ F.profile (z.1, z.2.1)) t₁' t₂')
    (hv : ∀ I ∈ ({J, J'} : Set _), ∀ (t : ExtSimplex l) Y,
      deriv (fun x ↦ F.profile (x, t.1)) Y = 0 → F.profile (Y, t.1) ∈
        Ioo ((I (Fin.last (k + n))).a 0 t) ((I (Fin.last (k + n))).b (Fin.last _) t))
    (hin : ∀ (t : ExtSimplex l), ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) t, (F.axisPoint ax 0 Y t.1, t) ∈ boxFamily J)
    (hin' : ∀ (t : ExtSimplex l), ∀ Y ∈ spanFold (lastTwoIntervals J')
        (fun z ↦ F.profile (z.1, z.2.1)) t, (F.axisPoint ax 0 Y t.1, t) ∈ boxFamily J')
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    (hJ' : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J')
    (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
      (simplexMembers (frameGraph h hJ α ρ o ho hU) s))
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
  rw [h.new_middle_frameGraph_iff hn hp hax a₀ hR o ho hU hJ' hμ'.isStarFold hin' hall',
    h.new_middle_frameGraph_iff hn hp hax a₀ hR o ho hU hJ hμ.isStarFold hin hall]
  refine forall_congr' fun t ↦ ?_
  obtain ⟨x₀, hx₀, -⟩ := h.inflected t.1
  exact (exists_descent_iff hμ' hx₀ (hv J' (mem_insert_of_mem _ rfl) t)).trans
    (exists_descent_iff hμ hx₀ (hv J (mem_insert _ _) t)).symm

end TangleGeneral.Higher
