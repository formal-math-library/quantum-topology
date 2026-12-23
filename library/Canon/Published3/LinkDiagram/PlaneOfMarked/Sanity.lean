/-
Tests for the plane diagram of a marked diagram, `Published3.planeOfMarked`.
-/
import Canon.Diagram.Marked.Sanity
import Canon.Lemmas.Diagram.MarkedOfPlane
import Canon.Published3.LinkDiagram.PlaneOfMarked

/-!
# Tests for the plane diagram of a marked diagram

* The figure-eight curve with each of its four corners marked.
* The Tait number of a marked knot diagram is the writhe of its plane diagram.
* Every plane diagram comes from a marked diagram, and two marked diagrams give the same plane
  diagram exactly when their curves are the same and their marked corners equal or opposite.
-/

namespace Published3.PlaneOfMarkedSanity

open Diagram
open scoped Manifold ContDiff

variable {n : ℕ}
  (M : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)

/-- The curves are those of the marked diagram. -/
theorem planeOfMarked_apply (i : Fin n) (t : ℝ) : planeOfMarked M i t = M i t :=
  rfl

/-- At a vertex the upper branch is the one that sweeps the marked corner when it is turned
counterclockwise. -/
theorem isOver_planeOfMarked_iff {i j : Fin n} {s t : ℝ} (h : M i s = M j t)
    (hne : ¬ SameParam i j s t) : (planeOfMarked M).IsOver i s ↔
      0 < planeDet (M.aheadSign i s • deriv (M i) s) (M.aheadSign j t • deriv (M j) t) :=
  exists_planeDet_pos_iff M h hne

/-- The rule in terms of the marks.  The marked corner is bounded by two halves ahead or by two
halves behind, or it is not; the second branch crosses the first from right to left, or it does not.
The first branch passes over when both are the case or neither. -/
theorem isOver_planeOfMarked_iff' {i j : Fin n} {s t : ℝ} (h : M i s = M j t)
    (hne : ¬ SameParam i j s t) : (planeOfMarked M).IsOver i s ↔
      ((M.IsAhead i s ↔ M.IsAhead j t) ↔ 0 < planeDet (deriv (M i) s) (deriv (M j) t)) := by
  have h0 : planeDet (deriv (M i) s) (deriv (M j) t) ≠ 0 :=
    (planeOfMarked M).planeDet_deriv_ne_zero h hne
  have h1 : ∀ (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
      planeDet (a • v) (b • w) = a * b * planeDet v w := fun a b v w => by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [isOver_planeOfMarked_iff M h hne, h1]
  unfold MarkedDiagram.aheadSign
  rcases h0.lt_or_gt with h0 | h0 <;> by_cases hi : M.IsAhead i s <;>
    by_cases hj : M.IsAhead j t <;> simp [hi, hj, h0, h0.le]

open Classical in
/-- A crossing is positive when the marked corner is bounded by two halves ahead or by two halves
behind. -/
theorem localWrithe_planeOfMarked {i j : Fin n} {s t : ℝ} (h : M i s = M j t)
    (hne : ¬ SameParam i j s t) : (planeOfMarked M).localWrithe (M i s) =
      if (M.IsAhead i s ↔ M.IsAhead j t) then 1 else -1 := by
  have h0 : planeDet (deriv (M i) s) (deriv (M j) t) ≠ 0 :=
    (planeOfMarked M).planeDet_deriv_ne_zero h hne
  have h1 := isOver_planeOfMarked_iff' M h hne
  by_cases ho : (planeOfMarked M).IsOver i s
  · refine ((planeOfMarked M).localWrithe_of_over h hne ho).trans (if_congr ?_ rfl rfl)
    exact (h1.1 ho).symm
  · have ho' : (planeOfMarked M).IsOver j t :=
      not_not.1 fun h' => ho (((planeOfMarked M).isOver_xor h hne).2 h')
    rw [h]
    refine ((planeOfMarked M).localWrithe_of_over h.symm (fun h' => hne h'.symm) ho').trans
      (if_congr ?_ rfl rfl)
    rw [h1] at ho
    change 0 < planeDet (deriv (M j) t) (deriv (M i) s) ↔ _
    rw [planeDet_swap, neg_pos, ← not_le, h0.symm.le_iff_lt]
    tauto

/-- The figure-eight curve with each of the four corners of its vertex marked. -/
theorem planeOfMarked_eight (a b : Bool) :
    planeOfMarked (MarkedDiagram.eight a b) = MarkedDiagram.eightPlane a b := by
  refine PlaneDiagram.ext (fun _ _ => rfl) fun i s => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  by_cases hx : ∃ t, eightCurve s = eightCurve t ∧ ¬ SameParam (0 : Fin 1) 0 s t
  · obtain ⟨t, h, hne⟩ := hx
    exact (isOver_planeOfMarked_iff (MarkedDiagram.eight a b) h hne).trans
      (MarkedDiagram.isOver_eightPlane_iff a b h hne).symm
  · refine iff_of_false (fun ⟨j, t, h, hne, _⟩ => hx ?_) fun ho => hx ?_
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      exact ⟨t, h, hne⟩
    · obtain ⟨j, t, h, hne⟩ := (MarkedDiagram.eightPlane a b).isOver_crossing ho
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact ⟨t, h, hne⟩

/-- The writhe is the Tait number of the marked diagram.  It tells right from left. -/
theorem writhe_planeOfMarked
    (M : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1) :
    (planeOfMarked M).writhe = M.tait 0 :=
  (MarkedDiagram.tait_eq_writhe M (planeOfMarked M) (fun _ => rfl) fun _ _ h hne =>
    isOver_planeOfMarked_iff M h hne).symm

/-- The crossing of the figure-eight curve is positive when the corner between the two halves ahead
or the opposite one is marked, and negative when one of the others is. -/
theorem writhe_planeOfMarked_eight (a b : Bool) :
    (planeOfMarked (MarkedDiagram.eight a b)).writhe = if a = b then 1 else -1 := by
  rw [writhe_planeOfMarked, MarkedDiagram.tait_eight]

/-- Every plane diagram comes from a marked diagram, the one in which a corner is marked at every
crossing that the upper branch sweeps when it is turned counterclockwise. -/
theorem planeOfMarked_ofPlane (D : PlaneDiagram n) : planeOfMarked (.ofPlane D) = D := by
  refine PlaneDiagram.ext (fun _ _ => rfl) fun i s => ?_
  by_cases hx : ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t
  · obtain ⟨j, t, h, hne⟩ := hx
    exact (isOver_planeOfMarked_iff (.ofPlane D) h hne).trans
      (MarkedDiagram.planeDet_aheadSign_ofPlane_pos_iff h hne)
  · exact iff_of_false (fun ho => hx ((planeOfMarked (.ofPlane D)).isOver_crossing ho))
      fun ho => hx (D.isOver_crossing ho)

/-- Two marked diagrams give the same plane diagram exactly when they have the same curves and, at
every vertex, the same or opposite marked corners. -/
theorem planeOfMarked_eq_iff {M M' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) n} : planeOfMarked M = planeOfMarked M' ↔
      (∀ i t, M i t = M' i t) ∧ ∀ i j s t, M i s = M j t → ¬ SameParam i j s t →
        ((M.IsAhead i s ↔ M.IsAhead j t) ↔ (M'.IsAhead i s ↔ M'.IsAhead j t)) := by
  have key : (∀ i t, M i t = M' i t) → ∀ {i j s t}, M i s = M j t → ¬ SameParam i j s t →
      (((planeOfMarked M).IsOver i s ↔ (planeOfMarked M').IsOver i s) ↔
        ((M.IsAhead i s ↔ M.IsAhead j t) ↔ (M'.IsAhead i s ↔ M'.IsAhead j t))) :=
    fun hc i j s t h hne => by
      rw [isOver_planeOfMarked_iff' M h hne, isOver_planeOfMarked_iff' M' (by rwa [← hc, ← hc]) hne,
        funext (hc i), funext (hc j)]
      tauto
  refine ⟨fun h => ?_, fun ⟨hc, ha⟩ => PlaneDiagram.ext hc fun i s => ?_⟩
  · have hc : ∀ i t, M i t = M' i t := fun i t =>
      congrFun (congrFun (congrArg PlaneDiagram.toFun h) i) t
    exact ⟨hc, fun i j s t hst hne => (key hc hst hne).1 (by rw [h])⟩
  · by_cases hx : ∃ j t, M i s = M j t ∧ ¬ SameParam i j s t
    · obtain ⟨j, t, hst, hne⟩ := hx
      exact (key hc hst hne).2 (ha i j s t hst hne)
    · refine iff_of_false (fun ho => hx ((planeOfMarked M).isOver_crossing ho)) fun ho => hx ?_
      obtain ⟨j, t, hst, hne⟩ := (planeOfMarked M').isOver_crossing ho
      exact ⟨j, t, by rw [hc, hc]; exact hst, hne⟩

end Published3.PlaneOfMarkedSanity
