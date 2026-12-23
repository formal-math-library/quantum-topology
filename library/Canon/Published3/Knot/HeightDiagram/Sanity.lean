/-
Tests for link diagrams with a height function.
-/
import Canon.Published3.Knot.HeightDiagram
import Canon.Lemmas.Links3.LinkProjection.OverlappingCircles

/-!
# Tests for `Published3.LinkProjection.IsHeightDiagram`

* Every Morse drawing is a diagram with a height function; circles side by side at the same height
  are one, but no Morse drawing.
* Drawings that are none, each for one reason: a curve with cusps, a curve with a flat top, and two
  circles of which one passes through the lowest point of the other.
* Next to a crossing each branch goes up or goes down.
-/

namespace Published3.LinkProjection

open Knot
open scoped Manifold ContDiff

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### Examples -/

/-- Every Morse drawing is a diagram with a height function: a crossing at a critical point of the
height would lie as high as a maximum or a minimum. -/
theorem IsMorseDrawing.isHeightDiagram (h : IsMorseDrawing L) : IsHeightDiagram L := by
  refine ⟨h.1, h.2.1, fun i t ht h0 => ?_⟩
  have hc : ContinuousAt (drawnHeight L i) t := ((L.contDiff_coord i 1).continuous).continuousAt
  rcases lt_or_gt_of_ne (h.2.1 i t h0) with h1 | h1
  · exact Sum.inl_ne_inr (@h.2.2 (Sum.inl ⟨_, i, t, rfl, isLocalMax_of_deriv_deriv_neg h1 h0 hc⟩)
      (Sum.inr (Sum.inr ⟨_, ht⟩)) rfl)
  · exact Sum.inl_ne_inr (Sum.inr_injective (@h.2.2
      (Sum.inr (Sum.inl ⟨_, i, t, rfl, isLocalMin_of_deriv_deriv_pos h1 h0 hc⟩))
      (Sum.inr (Sum.inr ⟨_, ht⟩)) rfl))

/-- The standing figure eight `t ↦ (sin t cos t, cos t)`, with one crossing half way between its
maximum and its minimum, is a diagram with a height function. -/
theorem isHeightDiagram_standingEight : IsHeightDiagram standingEight := by
  refine ⟨isRegular_standingEight, fun _ => cos_nondegenerate, fun i t ht => ?_⟩
  rw [multiplePoints_standingEight, shadow_standingEight] at ht
  have h1 : Real.cos t = 0 := (mk_eq_mk_iff.1 ht).2
  have h2 : deriv (drawnHeight standingEight i) t = -Real.sin t := (Real.hasDerivAt_cos t).deriv
  rw [h2]
  intro h3
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Circles side by side at the same height are a diagram with a height function, although their
maxima have the same height. -/
theorem isHeightDiagram_unlink (n : ℕ) : IsHeightDiagram (unlink n) :=
  ⟨isRegular_unlink n, fun _ => sin_nondegenerate, fun _ _ ht =>
    absurd (multiplePoints_unlink n ▸ ht) (Set.notMem_empty _)⟩

/-! ### Drawings without a height function -/

/-- Two circles of which one passes through the lowest point of the other are no diagram with a
height function, although their projection is regular and the critical points of the height are
non-degenerate. -/
theorem not_isHeightDiagram_overlappingCircles :
    IsRegular overlappingCircles ∧ ¬ IsHeightDiagram overlappingCircles :=
  ⟨isRegular_overlappingCircles, fun h =>
    h.2.2 0 _ overlappingCircles_critical.1 overlappingCircles_critical.2⟩

/-- The embedded curve `t ↦ (cos t, 2 sin t - sin² t)` is no diagram with a height function: its
maximum is degenerate. -/
theorem not_isHeightDiagram_flatCircle : IsRegular flatCircle ∧ ¬ IsHeightDiagram flatCircle :=
  ⟨isRegular_flatCircle, fun h => flatCircle_degenerate (h.2.1 0 (Real.pi / 2))⟩

/-- The curve `t ↦ (sin³ t, cos t)` is no diagram with a height function: it has cusps. -/
theorem not_isHeightDiagram_standingCusp : ¬ IsHeightDiagram standingCusp :=
  fun h => not_isRegular_standingCusp h.1

/-! ### Properties -/

/-- At a critical point of the height there is only one branch of the diagram. -/
theorem IsHeightDiagram.eq_of_shadow_eq (h : IsHeightDiagram L) {i j : Fin n} {s t : ℝ}
    (hs : deriv (drawnHeight L i) s = 0) (hst : shadow L i s = shadow L j t) : L i s = L j t := by
  by_contra hne
  exact h.2.2 i s (mem_crossings_vertProj_iff.2 ⟨i, j, s, t, rfl, hst.symm, hne⟩) hs

/-- Next to a crossing each branch goes up or goes down. -/
theorem IsHeightDiagram.strictMonoOn_or_strictAntiOn (h : IsHeightDiagram L) {i : Fin n} {t : ℝ}
    (ht : shadow L i t ∈ multiplePoints L) :
    ∃ ε > 0, StrictMonoOn (drawnHeight L i) (Set.Icc (t - ε) (t + ε)) ∨
      StrictAntiOn (drawnHeight L i) (Set.Icc (t - ε) (t + ε)) := by
  have hc : ContDiff ℝ ∞ (drawnHeight L i) := L.contDiff_coord i 1
  have hd : Continuous (deriv (drawnHeight L i)) := hc.continuous_deriv (by simp)
  rcases lt_or_gt_of_ne (h.2.2 i t ht) with h0 | h0
  · obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hd.continuousAt (Iio_mem_nhds h0))
    rw [Real.closedBall_eq_Icc] at h1
    exact ⟨ε, hε, Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuous.continuousOn
      fun x hx => h1 (interior_subset hx))⟩
  · obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hd.continuousAt (Ioi_mem_nhds h0))
    rw [Real.closedBall_eq_Icc] at h1
    exact ⟨ε, hε, Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuous.continuousOn
      fun x hx => h1 (interior_subset hx))⟩

end Published3.LinkProjection
