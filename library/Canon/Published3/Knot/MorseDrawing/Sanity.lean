/-
Tests for Morse drawings of links.
-/
import Canon.Published3.Knot.MorseDrawing
import Canon.Lemmas.Links3.LinkProjection.DrawnKnots
import Canon.Lemmas.Links3.LinkProjection.MorseDrawings

/-!
# Tests for `Published3.LinkProjection.IsMorseDrawing`

* Examples: a standing figure eight with one maximum, one minimum and one crossing; two circles side
  by side, one higher than the other, with two maxima.
* Drawings that are no Morse drawings, each for one reason: two circles at the same height, a curve
  with cusps, a curve with a flat top.
* In a Morse drawing a horizontal line passes through at most one crossing, and a crossing is
  neither a maximum nor a minimum.
* Morse drawings of links are the Morse drawings of graphs, `Published2.PlaneDrawing.IsMorse`,
  without vertices and arcs.
-/

namespace Published3.LinkProjection

open Knot
open scoped Manifold

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### Morse drawings -/

/-- The knot `t ↦ (sin t cos t, cos t, sin t)` has a Morse drawing, a standing figure eight: one
maximum at the height `1`, one minimum at the height `-1` and one crossing at the height `0`. -/
theorem isMorseDrawing_standingEight :
    IsMorseDrawing standingEight ∧ drawnMaxima standingEight = {!₂[0, 1]} ∧
      drawnMinima standingEight = {!₂[0, -1]} ∧ multiplePoints standingEight = {!₂[0, 0]} := by
  have h0 : Real.sin 0 * Real.cos 0 = 0 := by simp
  have h1 : Real.sin Real.pi * Real.cos Real.pi = 0 := by simp
  have hA : drawnMaxima standingEight = {!₂[0, 1]} := by
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, t, rfl, ht⟩
      rw [← h0]
      exact shadow_sideKnot_of_isLocalMax _ _ ht
    · rintro rfl
      exact ⟨0, 0, by rw [shadow_standingEight, h0, Real.cos_zero],
        (isLocalMax_cos_iff 0).2 Real.cos_zero⟩
  have hB : drawnMinima standingEight = {!₂[0, -1]} := by
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, t, rfl, ht⟩
      rw [← h1]
      exact shadow_sideKnot_of_isLocalMin _ _ ht
    · rintro rfl
      exact ⟨0, Real.pi, by rw [shadow_standingEight, h1, Real.cos_pi],
        (isLocalMin_cos_iff _).2 Real.cos_pi⟩
  refine ⟨⟨isRegular_standingEight, fun _ => cos_nondegenerate, ?_⟩, hA, hB,
    multiplePoints_standingEight⟩
  rw [hA, hB, multiplePoints_standingEight]
  refine injective_heights ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- Two circles side by side, one higher than the other, form a Morse drawing with two maxima: a
drawing of a 2-bridge link with two maxima. -/
theorem isMorseDrawing_steppedCircles :
    IsMorseDrawing steppedCircles ∧ drawnMaxima steppedCircles = {!₂[0, 1], !₂[3, 3 / 2]} := by
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hA : drawnMaxima steppedCircles = {!₂[0, 1], !₂[3, 3 / 2]} := by
    ext p
    constructor
    · rintro ⟨i, t, rfl, ht⟩
      rw [shadow_steppedCircles_of_isLocalMax ht]
      rcases key i with rfl | rfl
      · left
        norm_num
      · right
        norm_num
    · rintro (rfl | rfl)
      · refine ⟨0, Real.pi / 2, ?_, isLocalMax_drawnHeight_steppedCircles 0⟩
        rw [shadow_steppedCircles, Real.cos_pi_div_two, Real.sin_pi_div_two]
        norm_num
      · refine ⟨1, Real.pi / 2, ?_, isLocalMax_drawnHeight_steppedCircles 1⟩
        rw [shadow_steppedCircles, Real.cos_pi_div_two, Real.sin_pi_div_two]
        norm_num
  have hB : drawnMinima steppedCircles ⊆ {!₂[0, -1], !₂[3, -1 / 2]} := by
    rintro p ⟨i, t, rfl, ht⟩
    rw [shadow_steppedCircles_of_isLocalMin ht]
    rcases key i with rfl | rfl
    · left
      norm_num
    · right
      norm_num
  refine ⟨⟨isRegular_steppedCircles, steppedCircles_nondegenerate, ?_⟩, hA⟩
  rw [hA, multiplePoints_steppedCircles]
  refine injective_heights ?_ (fun p hp q hq => ?_) ?_ (fun p hp q hq => ?_) ?_ ?_
  · norm_num
  · rcases hB hp with rfl | rfl <;> rcases hB hq with rfl | rfl <;> norm_num
  · norm_num
  · rcases hB hq with rfl | rfl <;> rcases hp with rfl | rfl <;> norm_num
  · norm_num
  · norm_num

/-! ### Drawings that are no Morse drawings -/

/-- Two circles side by side at the same height are no Morse drawing: their maxima `(0, 1)` and
`(3, 1)` have the same height. -/
theorem not_isMorseDrawing_unlink : IsRegular (unlink 2) ∧ ¬ IsMorseDrawing (unlink 2) := by
  refine ⟨isRegular_unlink 2, fun h => ?_⟩
  have h1 : ∀ i : Fin 2, (!₂[3 * ((i : ℕ) : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      drawnMaxima (unlink 2) := fun i => ⟨i, Real.pi / 2, by
    rw [shadow_unlink, Real.cos_pi_div_two, Real.sin_pi_div_two, add_zero],
    (isLocalMax_sin_iff _).2 Real.sin_pi_div_two⟩
  have h2 := @h.2.2 (Sum.inl ⟨_, h1 0⟩) (Sum.inl ⟨_, h1 1⟩) rfl
  have h3 := (mk_eq_mk_iff.1 (congrArg Subtype.val (Sum.inl_injective h2))).1
  norm_num at h3

/-- The curve `t ↦ (sin³ t, cos t)` is no Morse drawing, although its one maximum and its one
minimum have different heights and it does not cross itself: it has cusps. -/
theorem not_isMorseDrawing_standingCusp : ¬ IsMorseDrawing standingCusp :=
  fun h => not_isRegular_standingCusp h.1

/-- The embedded curve `t ↦ (cos t, 2 sin t - sin² t)` is no Morse drawing: its maximum is
degenerate. -/
theorem not_isMorseDrawing_flatCircle : IsRegular flatCircle ∧ ¬ IsMorseDrawing flatCircle :=
  ⟨isRegular_flatCircle, fun h => flatCircle_degenerate (h.2.1 0 (Real.pi / 2))⟩

/-! ### Properties -/

/-- **Graphs**: a link has a Morse drawing exactly when its components, with period one, form a
Morse drawing of the graph without vertices whose strands are all closed. -/
theorem isMorseDrawing_iff_isMorse_graph : IsMorseDrawing L ↔
    Published2.PlaneDrawing.IsMorse Set.univ Empty.elim
      (fun i s => (shadow L i (2 * Real.pi * s) 0, shadow L i (2 * Real.pi * s) 1)) Empty.elim :=
  Published3.Links.MorseDrawing.isMorseDrawing_iff_isMorse L

/-- A horizontal line passes through at most one crossing of a Morse drawing. -/
theorem IsMorseDrawing.eq_of_height_eq (h : IsMorseDrawing L) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ multiplePoints L) (hq : q ∈ multiplePoints L) (hpq : p 1 = q 1) : p = q :=
  congrArg Subtype.val (Sum.inr_injective (Sum.inr_injective
    (@h.2.2 (Sum.inr (Sum.inr ⟨p, hp⟩)) (Sum.inr (Sum.inr ⟨q, hq⟩)) hpq)))

/-- At a crossing of a Morse drawing neither branch is horizontal. -/
theorem IsMorseDrawing.deriv_ne_zero (h : IsMorseDrawing L) {i : Fin n} {t : ℝ}
    (ht : shadow L i t ∈ multiplePoints L) : deriv (drawnHeight L i) t ≠ 0 := by
  intro h0
  have hc : ContinuousAt (drawnHeight L i) t := ((L.contDiff_coord i 1).continuous).continuousAt
  rcases lt_or_gt_of_ne (h.2.1 i t h0) with h1 | h1
  · have h2 := @h.2.2 (Sum.inl ⟨_, i, t, rfl, isLocalMax_of_deriv_deriv_neg h1 h0 hc⟩)
      (Sum.inr (Sum.inr ⟨_, ht⟩)) rfl
    exact Sum.inl_ne_inr h2
  · have h2 := @h.2.2 (Sum.inr (Sum.inl ⟨_, i, t, rfl, isLocalMin_of_deriv_deriv_pos h1 h0 hc⟩))
      (Sum.inr (Sum.inr ⟨_, ht⟩)) rfl
    exact Sum.inl_ne_inr (Sum.inr_injective h2)

end Published3.LinkProjection
