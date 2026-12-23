import Canon.Published.Diagram.CurveCrossing
import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.Lemmas.Diagram.ProjectionCrossings
import Mathlib

/-!
# Tests for the crossings of the projection of a space curve

* The two parameters of a crossing are different and play different roles; for an embedded curve,
  two parameters over one point give exactly one crossing.
* The sign does not change when the direction of the curve is reversed, and it changes when the
  curve is reflected in the plane of the diagram.
* For a knot diagram the overcrossings and the local writhe are given by these predicates, and so
  are the arrows and signs of the Gauss diagram of a long knot.
* The curve `(t ^ 2, t ^ 3 - t, t)` has one crossing, at the parameters `1` and `-1`; it is
  positive.
-/

namespace Published.Diagram.CurveCrossingSanity

open _root_.Diagram
open scoped Manifold

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}

/-! ### The roles of the two parameters -/

/-- The parameters of a crossing are different. -/
theorem ne_of_isCrossing (h : IsCrossing γ s t) : s ≠ t := by
  rintro rfl
  exact lt_irrefl _ h.2

/-- The overcrossing and the undercrossing cannot be exchanged. -/
theorem not_isCrossing_swap (h : IsCrossing γ s t) : ¬ IsCrossing γ t s :=
  fun h' => lt_asymm h.2 h'.2

/-- For an embedded curve two parameters over the same point of the plane give a crossing. -/
theorem isCrossing_or_isCrossing (hγ : Function.Injective γ) (hst : s ≠ t)
    (h : vertProj (γ s) = vertProj (γ t)) : IsCrossing γ s t ∨ IsCrossing γ t s := by
  have hne : γ s 2 ≠ γ t 2 := by
    intro h2
    refine hst (hγ ?_)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [vertProj, PiLp.toLp_apply, Matrix.cons_val] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact Or.inr ⟨h.symm, h2⟩
  · exact Or.inl ⟨h, h2⟩

/-! ### The sign -/

/-- The sign of a crossing does not change when the direction of the curve is reversed. -/
theorem isPositiveCrossing_reverse :
    IsPositiveCrossing (fun u => γ (-u)) (-s) (-t) ↔ IsPositiveCrossing γ s t := by
  have h (u : ℝ) : deriv (fun v => vertProj (γ (-v))) (-u) =
      -deriv (fun v => vertProj (γ v)) u := by
    rw [deriv_comp_neg (fun v => vertProj (γ v)), neg_neg]
  simp only [IsPositiveCrossing, IsCrossing, neg_neg, h, planeDet, PiLp.neg_apply]
  ring_nf

/-- The reflection in the plane of the diagram. -/
noncomputable def reflect (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, -p 2]

/-- Reflection in the plane of the diagram exchanges the two branches of every crossing. -/
theorem isCrossing_reflect : IsCrossing (fun u => reflect (γ u)) t s ↔ IsCrossing γ s t := by
  simp only [IsCrossing, reflect, PiLp.toLp_apply, Matrix.cons_val, neg_lt_neg_iff]
  exact and_congr_left fun _ => eq_comm

/-- Reflection in the plane of the diagram changes the sign of every transversal crossing. -/
theorem isPositiveCrossing_reflect (h : IsCrossing γ s t)
    (ht : planeDet (deriv (fun u => vertProj (γ u)) s) (deriv (fun u => vertProj (γ u)) t) ≠ 0) :
    IsPositiveCrossing (fun u => reflect (γ u)) t s ↔ ¬ IsPositiveCrossing γ s t := by
  have h' (p : EuclideanSpace ℝ (Fin 3)) : vertProj (reflect p) = vertProj p := by
    simp [vertProj, reflect]
  simp only [IsPositiveCrossing, isCrossing_reflect, h, h', true_and, not_lt]
  rw [planeDet] at ht
  simp only [planeDet]
  constructor
  · intro h1
    linarith
  · intro h1
    have := lt_of_le_of_ne h1 ht
    linarith

/-! ### Knot diagrams -/

section Knot

variable {D : PlaneDiagram 1}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The two parameters of a crossing are different points of the circle. -/
theorem not_sameParam (h : IsCrossing (L 0) s t) : ¬ SameParam (0 : Fin 1) 0 s t := by
  rintro ⟨-, k, hk⟩
  have h3 : L 0 s = L 0 t := by
    rw [← (L.periodic 0).int_mul k t, ← hk, add_sub_cancel]
  exact lt_irrefl _ (h3 ▸ h.2)

/-- In the diagram of a knot the branch at `s` is an overcrossing exactly when there is a crossing
with `s` as its upper parameter. -/
theorem isOver_iff (hD : D.IsProjectionOf L) : D.IsOver 0 s ↔ ∃ t, IsCrossing (L 0) s t := by
  constructor
  · intro h
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨t, by rw [← hD.1, ← hD.1, h1], (hD.2 _ _ _ _ h1 h2).1 h⟩
  · rintro ⟨t, h⟩
    exact (hD.2 0 0 s t (by rw [hD.1, hD.1, h.1]) (not_sameParam h)).2 h.2

open Classical in
/-- In the diagram of a knot the local writhe of a crossing is `1` exactly when the crossing is
positive, and `-1` otherwise. -/
theorem localWrithe_eq (hD : D.IsProjectionOf L) (h : IsCrossing (L 0) s t) :
    D.localWrithe (D 0 s) = if IsPositiveCrossing (L 0) s t then 1 else -1 := by
  rw [hD.localWrithe_eq (by rw [hD.1, hD.1, h.1]) (not_sameParam h)]
  have h1 : (fun u => vertProj (L 0 u)) = D 0 := funext fun u => (hD.1 0 u).symm
  simp only [IsPositiveCrossing, h, h1, h.2, true_and, true_iff]

end Knot

/-- The Gauss diagram of a long knot: its points are the parameters of the crossings, its arrows run
from the upper to the lower parameter, and the sign of an arrow is `1` exactly when the crossing is
positive. -/
theorem hasGaussDiagram_iff (K : Knot.LongKnot) (G : BasedGaussDiagram) :
    K.HasGaussDiagram G ↔ K.IsRegular ∧ ∃ θ : Fin (2 * G.arrows) → ℝ, StrictMono θ ∧
      (∀ i, G.isHead i = true → IsCrossing K (θ (G.partner i)) (θ i) ∧
        (G.sign i = 1 ↔ IsPositiveCrossing K (θ (G.partner i)) (θ i))) ∧
      ∀ s t, IsCrossing K s t → s ∈ Set.range θ ∧ t ∈ Set.range θ := by
  have hproj : K.proj = fun u => vertProj (K u) := rfl
  refine and_congr_right fun _ => exists_congr fun θ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun s t hst => ?_⟩
    · have h : IsCrossing K (θ (G.partner i)) (θ i) := ⟨(h1 i).1.symm, (h1 i).2.1 hi⟩
      exact ⟨h, (h2 i hi).trans (by rw [IsPositiveCrossing, hproj]; simp only [h, true_and])⟩
    · exact ⟨h3 s t (ne_of_isCrossing hst) hst.1,
        h3 t s (ne_of_isCrossing hst).symm hst.1.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_, fun s t hst h => ?_⟩
    · by_cases hi : G.isHead i = true
      · exact ⟨(h1 i hi).1.1.symm, iff_of_true hi (h1 i hi).1.2⟩
      · have hp : G.isHead (G.partner i) = true := by
          rw [G.isHead_partner, Bool.eq_false_of_not_eq_true hi, Bool.not_false]
        have h := (h1 _ hp).1
        rw [G.partner_partner] at h
        exact ⟨h.1, iff_of_false hi (lt_asymm h.2)⟩
    · rw [(h1 i hi).2, IsPositiveCrossing, hproj]
      simp only [(h1 i hi).1, true_and]
    · rcases isCrossing_or_isCrossing K.injective' hst h with h' | h'
      · exact (h2 s t h').1
      · exact (h2 t s h').2

/-! ### A curve with one crossing -/

/-- The curve `(t ^ 2, t ^ 3 - t, t)`, whose projection is a nodal cubic, has exactly one crossing,
at the parameters `1` and `-1`. -/
theorem isCrossing_nodal_iff :
    IsCrossing (fun u => !₂[u ^ 2, u ^ 3 - u, u]) s t ↔ s = 1 ∧ t = -1 := by
  constructor
  · rintro ⟨h, h2⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [vertProj, Matrix.cons_val] at h0 h1 h2
    have h3 : s = -t := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with h | h
      · exact absurd h h2.ne'
      · exact h
    subst h3
    have h4 : t * (t - 1) * (t + 1) = 0 := by linarith
    have ht : t < 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · simp only [vertProj, Matrix.cons_val]
      norm_num
    · simp only [Matrix.cons_val]
      norm_num

/-- The same curve with its parameter shifted by one has its crossing at `0` and `-2`. -/
theorem isCrossing_nodal_shift :
    IsCrossing (fun u => !₂[(u + 1) ^ 2, (u + 1) ^ 3 - (u + 1), u + 1]) 0 (-2) := by
  constructor
  · simp only [vertProj, Matrix.cons_val]
    norm_num
  · simp only [Matrix.cons_val]
    norm_num

/-- The crossing of the nodal curve is positive. -/
theorem isPositiveCrossing_nodal :
    IsPositiveCrossing (fun u => !₂[u ^ 2, u ^ 3 - u, u]) 1 (-1) := by
  refine ⟨isCrossing_nodal_iff.2 ⟨rfl, rfl⟩, ?_⟩
  have h (u : ℝ) : deriv (fun v : ℝ => vertProj !₂[v ^ 2, v ^ 3 - v, v]) u =
      !₂[2 * u, 3 * u ^ 2 - 1] := by
    refine HasDerivAt.deriv (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_)
    fin_cases i
    · simpa [vertProj] using hasDerivAt_pow 2 u
    · exact ((hasDerivAt_pow 3 u).sub (hasDerivAt_id' u)).congr_deriv (by simp)
  rw [h, h]
  simp only [planeDet, Matrix.cons_val]
  norm_num

end Published.Diagram.CurveCrossingSanity
