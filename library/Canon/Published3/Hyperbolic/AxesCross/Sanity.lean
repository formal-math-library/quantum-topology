/-
Tests for isometries with crossing axes.
-/
import Canon.Lemmas.Links3.Hyperbolic.AxesCross
import Canon.Published3.Hyperbolic.AxesCross

/-!
# Tests for isometries with crossing axes

* The axis of `z ↦ 4 z` crosses that of `z ↦ (2 z + 3) / (z + 2)`, but not that of
  `z ↦ (3 z - 1) / z`, and the translation `z ↦ z + 1` has no axis.
* No axis crosses itself, and the relation is symmetric.
* It does not depend on the choice of the axes.
* The axes of two Möbius maps cross if and only if both are hyperbolic and their commutator has a
  trace less than 2.
-/

namespace Published3.Hyperbolic

open Matrix MatrixGroups UpperHalfPlane

/-- The axes of `z ↦ 4 z` and `z ↦ (2 z + 3) / (z + 2)` cross. -/
theorem axesCross_example : AxesCross (.constSMul (slDilation 2 two_ne_zero))
    (.constSMul (slMk 2 3 1 2 (by norm_num))) := by
  rw [axesCross_slDilation_iff two_ne_zero (by norm_num)]
  norm_num [slMk]

/-- The axes of `z ↦ 4 z` and `z ↦ (3 z - 1) / z` do not cross. -/
theorem not_axesCross_example : ¬ AxesCross (.constSMul (slDilation 2 two_ne_zero))
    (.constSMul (slMk 3 (-1) 1 0 (by norm_num))) := by
  rw [axesCross_slDilation_iff two_ne_zero (by norm_num)]
  norm_num [slMk]

/-- The translation `z ↦ z + 1` has no axis, so no axis crosses it. -/
theorem not_axesCross_translation (g : ℍ ≃ᵢ ℍ) :
    ¬ AxesCross g (.constSMul (slTranslation 1)) := by
  rintro ⟨-, d, -, hd, -⟩
  have := four_lt_of_isAxis hd
  norm_num [slTranslation] at this

/-- No axis crosses itself. -/
theorem not_axesCross_self (g : ℍ ≃ᵢ ℍ) : ¬ AxesCross g g := by
  rintro ⟨c, d, hc, hd, z, -, hu⟩
  rw [range_eq_range_of_isAxis g.isometry hc hd] at hu
  have h := (hu (d 0) ⟨⟨0, rfl⟩, 0, rfl⟩).trans (hu (d 1) ⟨⟨1, rfl⟩, 1, rfl⟩).symm
  exact zero_ne_one (hd.1.injective h)

/-- The relation is symmetric. -/
theorem axesCross_comm {g h : ℍ ≃ᵢ ℍ} (hgh : AxesCross g h) : AxesCross h g := by
  obtain ⟨c, d, hc, hd, hz⟩ := hgh
  exact ⟨d, c, hd, hc, by simpa only [and_comm] using hz⟩

/-- The relation does not depend on the choice of the axes. -/
theorem axesCross_iff_of_isAxis {g h : ℍ ≃ᵢ ℍ} {c d : ℝ → ℍ} (hc : IsAxis g c) (hd : IsAxis h d) :
    AxesCross g h ↔ ∃! z, z ∈ Set.range c ∧ z ∈ Set.range d := by
  refine ⟨fun ⟨c', d', hc', hd', hz⟩ => ?_, fun hz => ⟨c, d, hc, hd, hz⟩⟩
  rwa [range_eq_range_of_isAxis g.isometry hc hc', range_eq_range_of_isAxis h.isometry hd hd']

/-- The axes of two Möbius maps cross if and only if both are hyperbolic and their commutator has a
trace less than 2. -/
theorem axesCross_iff_commutator (g h : SL(2, ℝ)) :
    AxesCross (.constSMul g) (.constSMul h) ↔ 4 < (g 0 0 + g 1 1) ^ 2 ∧
      4 < (h 0 0 + h 1 1) ^ 2 ∧ (g * h * g⁻¹ * h⁻¹) 0 0 + (g * h * g⁻¹ * h⁻¹) 1 1 < 2 := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.det_coe
  have hh : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact h.det_coe
  have h1 : (g * h * g⁻¹ * h⁻¹) 0 0 + (g * h * g⁻¹ * h⁻¹) 1 1 =
      (g 0 0 + g 1 1) ^ 2 * (h 0 0 * h 1 1 - h 0 1 * h 1 0) +
      (h 0 0 + h 1 1) ^ 2 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) +
      ((g * h) 0 0 + (g * h) 1 1) ^ 2 -
      (g 0 0 + g 1 1) * (h 0 0 + h 1 1) * ((g * h) 0 0 + (g * h) 1 1) -
      2 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) * (h 0 0 * h 1 1 - h 0 1 * h 1 0) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  rw [hg, hh] at h1
  rw [axesCross_iff, h1]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H => ?_, fun H => ?_⟩ <;> nlinarith

end Published3.Hyperbolic
