import Canon.Skein.Cluster.FockGoncharov.Tropical
import Mathlib.RingTheory.HahnSeries.Multiplication

namespace TropicalWideningLeadingCoeff

theorem neg_mem_and_sq_not_mem :
    HahnSeries.single (0 : ℤ) (-1 : ℚ) ∈ HahnSeries.withLeadingCoeffIn (Set.Iio (0 : ℚ)) ∧
      HahnSeries.single (0 : ℤ) (-1 : ℚ) * HahnSeries.single 0 (-1) ∉
        HahnSeries.withLeadingCoeffIn (Set.Iio (0 : ℚ)) := by
  refine ⟨⟨HahnSeries.single_ne_zero (by norm_num), ?_⟩, fun h => ?_⟩
  · rw [HahnSeries.leadingCoeff_of_single]
    exact Set.mem_Iio.2 (by norm_num)
  · have := h.2
    rw [HahnSeries.single_mul_single, HahnSeries.leadingCoeff_of_single] at this
    norm_num at this

theorem iio_not_semifield :
    (-1 : ℚ) ∈ Set.Iio (0 : ℚ) ∧ (-1 : ℚ) * (-1) ∉ Set.Iio (0 : ℚ) ∧
      (1 : ℚ) ∉ Set.Iio (0 : ℚ) ∧
        ∀ a ∈ Set.Iio (0 : ℚ), ∀ b ∈ Set.Iio (0 : ℚ), a + b ∈ Set.Iio 0 := by
  refine ⟨Set.mem_Iio.2 (by norm_num), by norm_num, by norm_num, fun a ha b hb => ?_⟩
  exact Set.mem_Iio.2 (add_neg (Set.mem_Iio.1 ha) (Set.mem_Iio.1 hb))

theorem one_sq_mem_ioi :
    HahnSeries.single (0 : ℤ) (1 : ℚ) * HahnSeries.single 0 1 ∈
      HahnSeries.withLeadingCoeffIn (Set.Ioi (0 : ℚ)) := by
  rw [HahnSeries.single_mul_single]
  refine ⟨HahnSeries.single_ne_zero (by norm_num), ?_⟩
  rw [HahnSeries.leadingCoeff_of_single]
  exact Set.mem_Ioi.2 (by norm_num)

end TropicalWideningLeadingCoeff
