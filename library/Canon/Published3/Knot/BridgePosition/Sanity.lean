/-
Tests for knots in bridge position.
-/
import Canon.Published3.Knot.BridgePosition
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.DividingPlane
import Canon.Lemmas.Links3.Knot.GraphKnot

/-!
# Tests for `Published3.IsBridgePosition`

* Values: the boundary of a saddle is in bridge position with two bridges, and its dividing planes
  are those between the heights `-1` and `1`; a Morse knot with a minimum above a maximum has no
  dividing plane; a knot with a flat maximum is not in bridge position.
* A knot in bridge position with `n` bridges has `n` minima and `2 n` critical points, and none of
  these lies on the dividing plane.
* Every Morse knot can be isotoped to bridge position with the same number of maxima, and the bridge
  number is the least number of bridges.
-/

namespace Published3.BridgePositionSanity

open Knot
open scoped Manifold

variable {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ} {c : ℝ}

/-- The boundary `t ↦ (cos t, sin t, cos 2t)` of a saddle is in bridge position with two bridges;
the dividing planes are those strictly between the heights `-1` of its minima and `1` of its maxima.
-/
theorem saddle (n : ℕ) (c : ℝ) :
    IsBridgePosition saddleKnot n c ↔ n = 2 ∧ -1 < c ∧ c < 1 := by
  constructor
  · rintro ⟨⟨-, h1⟩, h2, h3⟩
    refine ⟨by exact_mod_cast h1.symm.trans encard_heightMaxima_saddleKnot, ?_, ?_⟩
    · have h4 := h3 (Real.pi / 2) ((isLocalMin_height_saddleKnot_iff _).2 (by
        rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_pi]))
      rwa [height_saddleKnot_apply, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi] at h4
    · have h4 := h2 0 ((isLocalMax_height_saddleKnot_iff _).2 (by rw [mul_zero, Real.cos_zero]))
      rwa [height_saddleKnot_apply, mul_zero, Real.cos_zero] at h4
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨⟨isMorse_saddleKnot, encard_heightMaxima_saddleKnot⟩, fun t ht => ?_, fun t ht => ?_⟩
    · exact h2.trans_eq ((isLocalMax_height_saddleKnot_iff t).1 ht).symm
    · exact ((isLocalMin_height_saddleKnot_iff t).1 ht).trans_lt h1

/-- The height `5 cos t - 4 cos³ t` is a Morse function on the knot over the unit circle, but this
knot is not in bridge position: it has a minimum of height `1` and a maximum of height `-1`. -/
theorem threeHump (n : ℕ) (c : ℝ) :
    threeHumpKnot.IsMorse ∧ ¬ IsBridgePosition threeHumpKnot n c := by
  refine ⟨isMorse_threeHumpKnot, fun h => ?_⟩
  have h1 := h.2.1 _ isLocalMax_height_threeHumpKnot.1
  have h2 := h.2.2 _ isLocalMin_height_threeHumpKnot.1
  rw [isLocalMax_height_threeHumpKnot.2] at h1
  rw [isLocalMin_height_threeHumpKnot.2] at h2
  linarith

/-- The height `2 sin t - sin² t` has one maximum, above its one minimum, on the knot over the unit
circle, but the maximum is degenerate, and the knot is not in bridge position. -/
theorem flatTop (n : ℕ) (c : ℝ) : ¬ IsBridgePosition flatTopKnot n c :=
  fun h => not_isMorse_flatTopKnot h.1.1

/-- A knot in bridge position with `n` bridges has `n` minima. -/
theorem minima (h : IsBridgePosition K n c) :
    {p | ∃ t, K 0 t = p ∧ IsLocalMin (K.height 0) t}.encard = n :=
  (encard_heightMinima_eq h.1.1).trans h.1.2

/-- A knot in bridge position with `n` bridges has `2 n` critical parameters in a period. -/
theorem critical (h : IsBridgePosition K n c) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (K.height 0) t = 0}.encard = 2 * n :=
  (encard_critical_eq_two_mul_encard_heightMaxima h.1.1).trans (by rw [h.1.2])

/-- No critical point of the height lies on the dividing plane: the plane cuts the knot
transversely. -/
theorem transverse (h : IsBridgePosition K n c) {t : ℝ} (ht : K.height 0 t = c) :
    deriv (K.height 0) t ≠ 0 := by
  intro h0
  have hc : ContinuousAt (K.height 0) t := ((K.contDiff_coord 0 2).continuous).continuousAt
  rcases lt_or_gt_of_ne (h.1.1 0 t h0) with h1 | h1
  · exact (h.2.1 t (isLocalMax_of_deriv_deriv_neg h1 h0 hc)).ne' ht
  · exact (h.2.2 t (isLocalMin_of_deriv_deriv_pos h1 h0 hc)).ne ht

/-- Every Morse knot with `n` maxima can be isotoped to bridge position with `n` bridges. -/
theorem exists_isotopic (h : IsMorseWithMaxima K n) :
    ∃ K' c, K.IsotopicB K' ∧ IsBridgePosition K' n c := by
  obtain ⟨K', h1, h2, h3, c, h4⟩ := h.1.exists_isotopic_bridgePosition
  exact ⟨K', c, h1, ⟨h2, h3.trans h.2⟩, h4⟩

/-- The bridge number of a knot is the least number of bridges of an isotopic knot in bridge
position. -/
theorem bridgeNumber_isLeast
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsLeast {n | ∃ K' c, K.IsotopicB K' ∧ IsBridgePosition K' n c} (bridgeNumber K) := by
  constructor
  · obtain ⟨K', h1, h2, h3, -, c, h4⟩ := exists_isotopic_bridgePosition K
    exact ⟨K', c, h1, ⟨h2, h3⟩, h4⟩
  · rintro n ⟨K', c, h1, h2⟩
    exact bridgeNumber_le_of_isMorse h1 h2.1.1 h2.1.2

end Published3.BridgePositionSanity
