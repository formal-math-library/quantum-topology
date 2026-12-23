/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Geometry.GeronoLemniscate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-!
# Tests for the lemniscate of Gerono

* With half width `a` and half height `a / 2` the curve runs through the points of the quartic
  `x⁴ = a² (x² - y²)` and no others (`mem_range_iff`).
* It is closed with period one (`add_one`), passes through its node exactly when `2t` is an integer
  (`eq_node_iff`), and reaches the half width and the half height (`quarter`, `eighth`).
-/

namespace Published3

namespace GeronoLemniscateSanity

open Real

/-- **The quartic of Gerono.** The points of the curve of half width `a` and half height `a / 2` are
the solutions of `x⁴ = a² (x² - y²)`, where `x` and `y` are the coordinates from the node. -/
theorem mem_range_iff (m : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    z ∈ Set.range (geronoLemniscate m a (a / 2)) ↔
      (z - m).re ^ 4 = a ^ 2 * ((z - m).re ^ 2 - (z - m).im ^ 2) := by
  have key : ∀ φ : ℝ, a / 2 * sin (2 * φ) = a * (sin φ * cos φ) := fun φ => by
    rw [sin_two_mul]
    ring
  constructor
  · rintro ⟨t, rfl⟩
    have h4 : 4 * π * t = 2 * (2 * π * t) := by ring
    simp only [geronoLemniscate, add_sub_cancel_left, h4, key]
    have := sin_sq_add_cos_sq (2 * π * t)
    linear_combination (a ^ 4 * sin (2 * π * t) ^ 2) * this
  · intro h
    obtain ⟨φ, hx, hy⟩ : ∃ φ : ℝ, (z - m).re = a * sin φ ∧ (z - m).im = a * (sin φ * cos φ) := by
      by_cases hx : (z - m).re = 0
      · refine ⟨0, by simp [hx], ?_⟩
        have : a ^ 2 * (z - m).im ^ 2 = 0 := by
          rw [hx] at h
          linear_combination h
        simpa [ha.ne'] using this
      · have h1 : ((z - m).im / (z - m).re) ^ 2 + ((z - m).re / a) ^ 2 = 1 := by
          field_simp
          linear_combination h
        let u : ℂ := ⟨(z - m).im / (z - m).re, (z - m).re / a⟩
        have hu : ‖u‖ = 1 := by
          rw [← pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, ← h1]
          ring
        have hu0 : u ≠ 0 := fun e => by simp [e] at hu
        refine ⟨Complex.arg u, ?_, ?_⟩
        · rw [Complex.sin_arg, hu, div_one]
          show _ = a * ((z - m).re / a)
          field_simp
        · rw [Complex.sin_arg, Complex.cos_arg hu0, hu, div_one, div_one]
          show _ = a * ((z - m).re / a * ((z - m).im / (z - m).re))
          field_simp
    refine ⟨φ / (2 * π), ?_⟩
    have e : 2 * π * (φ / (2 * π)) = φ := by field_simp
    have e' : 4 * π * (φ / (2 * π)) = 2 * φ := by field_simp; ring
    rw [geronoLemniscate, e, e', key, ← hx, ← hy]
    exact add_sub_cancel m z

/-- The curve is closed, with period one. -/
theorem add_one (m : ℂ) (w h t : ℝ) : geronoLemniscate m w h (t + 1) = geronoLemniscate m w h t := by
  have e1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  have e2 : 4 * π * (t + 1) = 4 * π * t + 2 * π + 2 * π := by ring
  rw [geronoLemniscate, e1, e2, sin_add_two_pi, sin_add_two_pi, sin_add_two_pi]
  rfl

/-- The curve is at its node twice in a period, when `2t` is an integer. -/
theorem eq_node_iff (m : ℂ) {w : ℝ} (hw : w ≠ 0) (h t : ℝ) :
    geronoLemniscate m w h t = m ↔ ∃ k : ℤ, 2 * t = k := by
  have e : geronoLemniscate m w h t = m ↔ sin (2 * π * t) = 0 := by
    rw [geronoLemniscate, add_eq_left, Complex.ext_iff]
    refine ⟨fun hh => (mul_eq_zero.1 hh.1).resolve_left hw, fun hh => ⟨?_, ?_⟩⟩
    · show w * sin (2 * π * t) = 0
      rw [hh, mul_zero]
    · show h * sin (4 * π * t) = 0
      rw [show 4 * π * t = 2 * (2 * π * t) by ring, sin_two_mul, hh]
      ring
  rw [e, sin_eq_zero_iff]
  refine exists_congr fun k => ⟨fun hh => ?_, fun hh => ?_⟩
  · have := pi_pos
    apply mul_left_cancel₀ pi_ne_zero
    linear_combination -hh
  · linear_combination -π * hh

/-- After a quarter of the period the curve is at its right end. -/
theorem quarter (m : ℂ) (w h : ℝ) : geronoLemniscate m w h (1 / 4) = m + w := by
  rw [geronoLemniscate, show 2 * π * (1 / 4) = π / 2 by ring, show 4 * π * (1 / 4) = π by ring,
    sin_pi_div_two, sin_pi]
  simp [Complex.ext_iff]

/-- After an eighth of the period the curve is at its greatest height. -/
theorem eighth (m : ℂ) (w h : ℝ) : (geronoLemniscate m w h (1 / 8)).im = m.im + h := by
  rw [geronoLemniscate, show 4 * π * (1 / 8) = π / 2 by ring, sin_pi_div_two]
  simp

end GeronoLemniscateSanity

end Published3
